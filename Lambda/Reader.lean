import Lean
import Lambda.Format

/-!
# Reader for one-line lambda terms

`λ% <term>` reads the rest of the line as a lambda term in the format of `Lambda.Format`
and hands it to Lean unchanged. It proves nothing: the kernel checks the term against the
stated theorem like any other proof.

`#lemma_free thm` then confirms the proof cites no theorem at all, only definitions,
inductive types and axioms, and prints the axioms.
-/

open Lean Elab Term Meta Parser

namespace Lambda

/-! ## Parser: `λ%` followed by the raw rest of the line -/

/-- Skips to the end of the line. The term is not copied: the elaborator reads it in place. -/
def rawLineFn : ParserFn := fun c s =>
  let input := c.inputString
  let start := s.pos
  let rec go (p : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => p
    | fuel + 1 =>
      if h : p < input.utf8ByteSize then
        if input.getUTF8Byte ⟨p⟩ h == 10 then p else go (p + 1) fuel
      else p
  let stop : String.Pos.Raw := ⟨go start.byteIdx input.utf8ByteSize⟩
  let s := s.setPos stop
  s.pushSyntax (Syntax.atom (SourceInfo.original "".toRawSubstring start "".toRawSubstring stop) "")

def rawLine : Parser := { fn := rawLineFn }

@[combinator_formatter rawLine] def rawLine.formatter : PrettyPrinter.Formatter := pure ()
@[combinator_parenthesizer rawLine] def rawLine.parenthesizer : PrettyPrinter.Parenthesizer := pure ()

@[term_parser] def lambdaTerm := leading_parser:maxPrec "λ%" >> rawLine

/-! ## Text → `Expr` -/

structure St where
  pos : Nat := 0
  depth : Nat := 0
  scope : Std.HashMap String Nat := {}
  consts : Std.HashMap String Expr := {}
  share : Std.HashMap Expr Expr := {}
  labels : Array Expr := #[]

abbrev R := StateT St (Except String)

@[inline] def hc (e : Expr) : R Expr := do
  match (← get).share[e]? with
  | some e' => pure e'
  | none => modify (fun s => { s with share := s.share.insert e e }); pure e

structure LevelP where
  s : ByteArray
  stop : Nat

def isDigitB (b : UInt8) : Bool := b ≥ 48 && b ≤ 57

/-- Split a name on dots, honouring `«…»`. -/
def parseName (s : String) : Name := Id.run do
  let mut n := Name.anonymous
  let mut cur := ""
  let mut inEsc := false
  let mut wasEsc := false
  for c in s.toList do
    if inEsc then
      if c == '»' then inEsc := false else cur := cur.push c
    else if c == '«' then inEsc := true; wasEsc := true
    else if c == '.' then
      n := if !wasEsc && !cur.isEmpty && cur.all Char.isDigit then .num n cur.toNat! else
        (if wasEsc && cur.isEmpty && n.isAnonymous then n else .str n cur)
      cur := ""; wasEsc := false
    else cur := cur.push c
  n := if !wasEsc && !cur.isEmpty && cur.all Char.isDigit then .num n cur.toNat! else .str n cur
  return n

partial def parseLevel (cs : Array Char) (i : Nat) : Except String (Level × Nat) := do
  let rec ident (j : Nat) (acc : String) : String × Nat :=
    if h : j < cs.size then
      let c := cs[j]
      if c == ',' || c == '}' || c == '{' || c == '+' then (acc, j) else ident (j + 1) (acc.push c)
    else (acc, j)
  let (w, j) := ident i ""
  let (base, j) ← (do
    if w == "max" || w == "imax" then
      if cs[j]? == some '{' then
        let (a, j) ← parseLevel cs (j + 1)
        unless cs[j]? == some ',' do throw "level: expected ,"
        let (b, j) ← parseLevel cs (j + 1)
        unless cs[j]? == some '}' do throw "level: expected }"
        return ((if w == "max" then mkLevelMax a b else mkLevelIMax a b), j + 1)
    if !w.isEmpty && w.all Char.isDigit then return (Level.ofNat w.toNat!, j)
    if w.isEmpty then throw "level: empty"
    return (mkLevelParam (parseName w), j) : Except String (Level × Nat))
  if cs[j]? == some '+' then
    let (k, j) := ident (j + 1) ""
    return (base.addOffset k.toNat!, j)
  return (base, j)

partial def parseLevels (s : String) : Except String (List Level) := do
  let cs := s.toList.toArray
  let rec go (i : Nat) (acc : List Level) : Except String (List Level) := do
    let (l, j) ← parseLevel cs i
    if cs[j]? == some ',' then go (j + 1) (l :: acc) else return (l :: acc).reverse
  go 0 []

def hexVal (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87

/-- Turn a constant token (`Name` or `Name.{levels}`) into an expression. -/
def constOfToken (tok : String) : Except String Expr := do
  match tok.splitOn ".{" with
  | [n] => return mkConst (parseName n)
  | [n, ls] =>
    let ls ← parseLevels (ls.dropEnd 1).toString
    if n == "Sort" then
      match ls with
      | [l] => return mkSort l
      | _ => throw "Sort takes one level"
    return mkConst (parseName n) ls
  | _ => throw s!"bad constant token {tok}"

/-- Split on a separator character, not breaking inside `«…»`. -/
def splitOutside (s : String) (sep : Char) (once : Bool := false) : List String := Id.run do
  let mut parts : Array String := #[]
  let mut cur := ""
  let mut esc := false
  let mut done := false
  for c in s.toList do
    if esc then
      cur := cur.push c
      if c == '»' then esc := false
    else if c == '«' then
      esc := true; cur := cur.push c
    else if c == sep && !done then
      parts := parts.push cur; cur := ""
      if once then done := true
    else cur := cur.push c
  return (parts.push cur).toList

def parseDataValue (s : String) : Except String DataValue := do
  let rest := (s.drop 1).toString
  match s.front with
  | 's' =>
    let cs := rest.toList.toArray
    let mut bytes := ByteArray.empty
    for i in [0:cs.size/2] do
      bytes := bytes.push (UInt8.ofNat (hexVal cs[2*i]! * 16 + hexVal cs[2*i+1]!))
    match String.fromUTF8? bytes with
    | some v => return .ofString v
    | none => throw "bad string in annotation"
  | 'b' => return .ofBool (rest == "1")
  | 'n' => return .ofName (parseName rest)
  | '#' => return .ofNat rest.toNat!
  | 'i' => return .ofInt (if rest.front == '-' then - ((rest.drop 1).toString.toNat! : Int) else rest.toNat!)
  -- Lean's recursion marker stores a pointer into the original source file. The term is the
  -- same with or without it, so the pointer is left behind.
  | 'x' => return .ofSyntax .missing
  | _ => throw "bad annotation value"

def parseMData (tok : String) : Except String MData := do
  let inner := ((tok.drop 2).toString.dropEnd 1).toString
  if inner.isEmpty then return {}
  let mut entries : List (Name × DataValue) := []
  for kv in splitOutside inner ';' do
    match splitOutside kv '=' (once := true) with
    | [k, v] => entries := entries ++ [(parseName k, ← parseDataValue v)]
    | _ => throw s!"bad annotation {tok}"
  return ⟨entries⟩

def setLabel (ls : Array Expr) (n : Nat) (e : Expr) : Array Expr :=
  if n < ls.size then ls.set! n e
  else (ls ++ Array.replicate (n - ls.size) (default : Expr)).push e

/-- The text being read: bytes `[0, stop)` of `s`, read in place. -/
structure Src where
  s : String
  stop : Nat

@[inline] def Src.byte (i : Src) (p : Nat) : UInt8 :=
  if p < i.stop then
    if h : p < i.s.utf8ByteSize then i.s.getUTF8Byte ⟨p⟩ h else 0
  else 0

section
variable (inp : Src)

@[inline] def peek : R UInt8 := do
  return inp.byte (← get).pos

partial def skipWs : R Unit := do
  let p := (← get).pos
  if inp.byte p == 32 then
    modify fun s => { s with pos := p + 1 }
    skipWs

/-- Read one atom token: up to whitespace or a parenthesis, not breaking inside `«…»`. -/
partial def readToken : R String := do
  let start := (← get).pos
  let rec go (p : Nat) (esc : Bool) : Nat :=
    if p < inp.stop then
      let b := inp.byte p
      if esc then
        if b == 0xC2 && inp.byte (p + 1) == 0xBB then go (p + 2) false else go (p + 1) true
      else if b == 0xC2 && inp.byte (p + 1) == 0xAB then go (p + 2) true
      else if b == 32 || b == 40 || b == 41 then p
      else go (p + 1) false
    else p
  let stop := go start false
  modify fun s => { s with pos := stop }
  pure (String.Pos.Raw.extract inp.s ⟨start⟩ ⟨stop⟩)

def expectClose : R Unit := do
  skipWs inp
  if (← peek inp) != 41 then throw s!"expected ) at byte {(← get).pos}"
  modify fun s => { s with pos := s.pos + 1 }

def atom (tok : String) : R Expr := do
  if tok.isEmpty then throw s!"unexpected input at byte {(← get).pos}"
  let c := tok.front
  if c.isDigit then return ← hc (mkBVar tok.toNat!)
  if c == '#' then return ← hc (mkRawNatLit (tok.drop 1).toString.toNat!)
  if c == '%' then
    let cs := (tok.drop 1).toString.toList.toArray
    let mut bytes := ByteArray.empty
    for i in [0:cs.size/2] do
      bytes := bytes.push (UInt8.ofNat (hexVal cs[2*i]! * 16 + hexVal cs[2*i+1]!))
    match String.fromUTF8? bytes with
    | some s => return ← hc (mkStrLit s)
    | none => throw "bad string literal"
  let st ← get
  if let some lvl := st.scope[tok]? then return ← hc (mkBVar (st.depth - lvl - 1))
  if let some e := st.consts[tok]? then return e
  let e ← hc (← (constOfToken tok : Except String Expr))
  modify fun s => { s with consts := s.consts.insert tok e }
  return e

partial def readNat (acc : Nat := 0) : R Nat := do
  let b ← peek inp
  if isDigitB b then
    modify fun s => { s with pos := s.pos + 1 }
    readNat (acc * 10 + (b.toNat - 48))
  else return acc

partial def term : R Expr := do
  skipWs inp
  if (← peek inp) == 36 then
    -- `$n:term` remembers a sub-term, `$n` repeats it
    modify fun s => { s with pos := s.pos + 1 }
    let n ← readNat inp
    if (← peek inp) == 58 then
      modify fun s => { s with pos := s.pos + 1 }
      let e ← term
      modify fun s => { s with labels := setLabel s.labels n e }
      return e
    else
      match (← get).labels[n]? with
      | some e => return e
      | none => throw s!"unknown label ${n}"
  if (← peek inp) != 40 then
    return ← atom (← readToken inp)
  modify fun s => { s with pos := s.pos + 1 }
  skipWs inp
  if (← peek inp) == 40 || (← peek inp) == 36 then
    return ← appTail (← term)
  let head ← readToken inp
  if head == "λ" || head == "∀" then
    let t ← term
    modify fun s => { s with depth := s.depth + 1 }
    let b ← term
    modify fun s => { s with depth := s.depth - 1 }
    expectClose inp
    hc (if head == "λ" then mkLambda `x .default t b else mkForall `x .default t b)
  else if head == "π" then
    skipWs inp
    let sn := parseName (← readToken inp)
    skipWs inp
    let i := (← readToken inp).toNat!
    let e ← term
    expectClose inp
    hc (mkProj sn i e)
  else if head.startsWith "@[" then
    let d ← (parseMData head : Except String MData)
    let e ← term
    expectClose inp
    hc (mkMData d e)
  else if head == "let" || head == "have" || head == "lemma" then
    -- A chain of bindings is read in a loop so that depth costs no stack.
    let mut binds : Array (String × Name × String × Option Nat × Expr × Expr) := #[]
    let mut first := true
    let mut kind := head
    repeat
      if !first then
        -- is the body another `(let …`?
        skipWs inp
        let save := (← get).pos
        if (← peek inp) != 40 then break
        modify fun s => { s with pos := s.pos + 1 }
        skipWs inp
        if (← peek inp) == 40 then
          modify fun s => { s with pos := save }
          break
        let h ← readToken inp
        if h != "let" && h != "have" && h != "lemma" then
          modify fun s => { s with pos := save }
          break
        kind := h
      first := false
      skipWs inp
      let nm ← readToken inp
      let t ← term
      let v ← term
      let st ← get
      binds := binds.push (kind, parseName nm, nm, st.scope[nm]?, t, v)
      set { st with scope := (if nm == "_" then st.scope else st.scope.insert nm st.depth),
                    depth := st.depth + 1 }
    let mut body ← term
    for (k, n, tok, old, t, v) in binds.reverse do
      expectClose inp
      modify fun s => { s with depth := s.depth - 1,
                               scope := match old with
                                 | some o => s.scope.insert tok o
                                 | none => s.scope.erase tok }
      body ← if k == "lemma" then do hc (mkApp (← hc (mkLambda n .default t body)) v)
        else hc (mkLet n t v body (nondep := k == "have"))
    return body
  else
    appTail (← atom head)
where
  appTail (f : Expr) : R Expr := do
    let mut f := f
    repeat
      skipWs inp
      if (← peek inp) == 41 then
        modify fun s => { s with pos := s.pos + 1 }
        break
      f ← hc (mkApp f (← term))
    return f

end

/-- Reads `(let NAME T V` and stops before the body. `none` if what follows is not a lemma
binding, in which case nothing is consumed. -/
def bindingHead (inp : Src) : R (Option (String × Expr × Expr)) := do
  skipWs inp
  let save := (← get).pos
  if (← peek inp) != 40 then return none
  modify fun s => { s with pos := s.pos + 1 }
  skipWs inp
  if (← peek inp) == 40 || (← peek inp) == 36 then
    modify fun s => { s with pos := save }
    return none
  let h ← readToken inp
  if h != "let" then
    modify fun s => { s with pos := save }
    return none
  skipWs inp
  let nm ← readToken inp
  if nm == "_" then
    modify fun s => { s with pos := save }
    return none
  let t ← term inp
  let v ← term inp
  return some (nm, t, v)

/-- Reads the term written in bytes `[start, stop)` of `s`. -/
def readTerm (s : String) (start : Nat := 0) (stop : Nat := s.utf8ByteSize) : Except String Expr := do
  let inp : Src := { s, stop }
  let (e, st) ← (term inp).run { pos := start }
  let rec rest (p : Nat) (fuel : Nat) : Bool :=
    match fuel with
    | 0 => true
    | fuel + 1 => if p < stop then (inp.byte p == 32 || inp.byte p == 13) && rest (p + 1) fuel else true
  unless rest st.pos (stop - st.pos) do throw s!"trailing input at byte {st.pos}"
  return e

@[term_elab lambdaTerm] def elabLambdaTerm : TermElab := fun stx _ => do
  let .atom (.original _ start _ stop) _ := stx[1]
    | throwError "λ%: expected a term on the rest of the line"
  match readTerm (← getFileMap).source start.byteIdx stop.byteIdx with
  | .ok e => return e
  | .error msg => throwError "λ%: {msg}"

/-! ## `#lemma_free` -/

/-- Confirms that the proof of a theorem mentions no theorem, and reports its size and axioms. -/
elab "#lemma_free " id:ident : command => do
  let n ← Lean.Elab.Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let some ci := env.find? n | throwError "unknown constant {n}"
  let some v := ci.value? (allowOpaque := true) | throwError "{n} has no proof term"
  let used := v.getUsedConstants
  let thms := used.filter fun c => match env.find? c with
    | some (.thmInfo _) => true
    | _ => false
  unless thms.isEmpty do
    throwError "{n} cites {thms.size} theorems, e.g. {thms.toList.take 5}"
  let axs ← Lean.collectAxioms n
  logInfo m!"{n}: one term, cites 0 theorems, uses {used.size} definitions/constructors; axioms: {axs.toList}"

/-! ## `#check_line_stepwise`

A line too long for the kernel to hold as one term can still be checked from its text. The
line is a chain `(let L₁ T₁ V₁ (let L₂ T₂ V₂ … V))`, each `Lᵢ` named after the theorem it was
inlined from. This reads the line front to back and, for each lemma in turn:

* reads `Tᵢ` and `Vᵢ`, taking the lemma names inside them to mean the theorems they are named after;
* compares them with Lean's own statement and proof term for that theorem;
* confirms every theorem they cite is a lemma bound earlier in the line;
* has the kernel check `Vᵢ : Tᵢ` afresh.

It ends by checking the final term `V` against the stated theorem. So it confirms that the line
holds, lemma for lemma, proof terms the kernel accepts. It does not run the kernel on the line as
one term. -/

@[inline] def byteAt (s : String) (i : Nat) : UInt8 :=
  if h : i < s.utf8ByteSize then s.getUTF8Byte ⟨i⟩ h else 0

/-- Position of the first `λ% ` at or after byte `i`. -/
partial def findMarker (s : String) (i : Nat) : Option Nat :=
  if i + 3 < s.utf8ByteSize then
    if byteAt s i == 0xCE && byteAt s (i + 1) == 0xBB && byteAt s (i + 2) == 0x25
        && byteAt s (i + 3) == 0x20 then some i
    else findMarker s (i + 1)
  else none

partial def lineStart (s : String) (i : Nat) : Nat :=
  if i == 0 then 0 else if byteAt s (i - 1) == 10 then i else lineStart s (i - 1)

partial def lineEnd (s : String) (i : Nat) : Nat :=
  if i < s.utf8ByteSize then (if byteAt s i == 10 then i else lineEnd s (i + 1)) else i

/-- Lean's recursion marker carries a pointer into the source file that the line leaves behind;
drop it on Lean's side too before comparing. -/
partial def dropSourcePointers (e : Expr) : Expr :=
  e.replace fun
    | .mdata d b =>
      if d.entries.any (fun (_, v) => v matches .ofSyntax _) then
        some (.mdata ⟨d.entries.map fun (k, v) => (k, match v with | .ofSyntax _ => .ofSyntax .missing | v => v)⟩
          (dropSourcePointers b))
      else none
    | _ => none

structure StepResult where
  lemmas : Nat := 0
  /-- lemmas whose statement and proof term are identical to Lean's own -/
  identical : Nat := 0
  different : Array String := #[]
  failed : Array (String × String) := #[]
  /-- lemmas citing a theorem the line has not bound before them -/
  unbound : Array (String × String) := #[]
  root : Option String := none

/-- A theorem cited in `e` that is not among the lemmas bound so far. -/
def citesUnbound (kenv : Kernel.Environment) (bound : Std.HashSet Expr) (e : Expr) : Option Expr :=
  e.find? fun
    | c@(.const n _) => (kenv.find? n matches some (.thmInfo _)) && !bound.contains c
    | _ => false

def stepwise (kenv : Kernel.Environment) (src : String) (start stop : Nat) (lps : List Name)
    (stmt : Expr) (progress : String → IO Unit) : IO StepResult := do
  let inp : Src := { s := src, stop }
  let mut st : St := { pos := start }
  let mut res : StepResult := {}
  let mut bound : Std.HashSet Expr := {}
  let t0 ← IO.monoMsNow
  repeat
    match (bindingHead inp).run st with
    | .error msg => throw (IO.userError s!"parse error after {res.lemmas} lemmas: {msg}")
    | .ok (none, st') =>
      st := st'
      break
    | .ok (some (nm, t, v), st') =>
      -- names are never put in scope, so a lemma name reads as the theorem of that name
      st := { st' with share := {}, labels := #[] }
      -- 1. the same as Lean's own term?
      let same : Bool := match constOfToken nm with
        | .ok (.const n ls) => match kenv.find? n with
          | some ci => match ci.value? (allowOpaque := true) with
            | some v0 =>
              let t0 := ci.type.instantiateLevelParams ci.levelParams ls
              let v0 := v0.instantiateLevelParams ci.levelParams ls
              (t == t0 || t == dropSourcePointers t0) && (v == v0 || v == dropSourcePointers v0)
            | none => false
          | none => false
        | _ => false
      if same then res := { res with identical := res.identical + 1 }
      else
        res := { res with different := res.different.push nm }
        progress s!"DIFFERENT from Lean's term: {nm}"
      -- 2. cites only lemmas the line has already bound?
      match (citesUnbound kenv bound t).orElse fun _ => citesUnbound kenv bound v with
      | some c =>
        res := { res with unbound := res.unbound.push (nm, toString c) }
        progress s!"UNBOUND {nm} cites {c}"
      | none => pure ()
      if let .ok c := constOfToken nm then bound := bound.insert c
      -- 3. the kernel, afresh
      let tk ← IO.monoMsNow
      match kenv.addDeclCore 0 100000000 (.thmDecl { name := `line.lemma, levelParams := lps, type := t, value := v }) none with
      | .ok _ => pure ()
      | .error ex =>
        let msg ← (ex.toMessageData {}).toString
        res := { res with failed := res.failed.push (nm, (msg.take 400).toString) }
        progress s!"FAILED {nm}: {(msg.take 200).toString}"
      let td ← IO.monoMsNow
      if td - tk > 10000 then progress s!"  lemma {res.lemmas + 1} {nm}: kernel took {(td - tk) / 1000} s"
      res := { res with lemmas := res.lemmas + 1 }
      if res.lemmas % 2000 == 0 then
        progress s!"{res.lemmas} lemmas, {st.pos / 1048576} MB read, {((← IO.monoMsNow) - t0) / 1000} s, {res.failed.size} failed, {res.different.size} different"
  match (term inp).run st with
  | .error msg => throw (IO.userError s!"parse error in the final term: {msg}")
  | .ok (v, _) =>
    if let some c := citesUnbound kenv bound v then
      res := { res with unbound := res.unbound.push ("the final term", toString c) }
    match kenv.addDeclCore 0 100000000 (.thmDecl { name := `line.«the theorem», levelParams := lps, type := stmt, value := v }) none with
    | .ok _ => pure ()
    | .error ex => res := { res with root := some (← (ex.toMessageData {}).toString) }
  progress s!"done: {res.lemmas} lemmas, {((← IO.monoMsNow) - t0) / 1000} s, {res.failed.size} failed, {res.different.size} different, {res.unbound.size} citing an unbound theorem, final term {if res.root.isNone then "ok" else "FAILED"}"
  return res

open Lean.Elab.Command in
/-- `#check_line_stepwise "File.lean"` checks the first `theorem … := λ% …` line of the file one
lemma at a time. Progress is appended to `File.lean.progress`. -/
elab "#check_line_stepwise " file:str : command => do
  let src ← IO.FS.readFile file.getString
  let some m := findMarker src 0 | throwError "no `λ% ` line in {file.getString}"
  let head := String.Pos.Raw.extract src ⟨lineStart src m⟩ ⟨m⟩
  let stop := lineEnd src m
  -- head is `theorem NAME : STATEMENT := `
  let body := ((head.drop "theorem ".length).toString.dropEnd " := ".length).toString
  let some nameStr := (body.splitOn " : ").head? | throwError "cannot read the theorem header"
  let stmtStr := (body.drop (nameStr.length + 3)).toString
  let (nm, lps) : String × List Name := match nameStr.splitOn ".{" with
    | [n, us] => (n, ((us.dropEnd 1).toString.splitOn ",").map fun u => Name.mkSimple u.trimAscii.toString)
    | _ => (nameStr, [])
  let stmt ← liftTermElabM <| Term.withLevelNames lps do
    let stx ← ofExcept <| Parser.runParserCategory (← getEnv) `term stmtStr
    let ty ← Term.elabType stx
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars ty
  let progress (msg : String) : IO Unit := do
    let h ← IO.FS.Handle.mk (file.getString ++ ".progress") .append
    h.putStrLn msg
    h.flush
  let res ← stepwise (← getEnv).toKernelEnv src (m + 4) stop lps stmt progress
  let summary := m!"{nm} : {stmtStr}\n{res.lemmas} lemmas read from the line: {res.identical} identical to Lean's own statement and proof term, {res.lemmas - res.failed.size} accepted by the kernel, {res.unbound.size} citing a theorem not bound earlier in the line; final term {if res.root.isNone then "accepted" else "REJECTED"}"
  if res.failed.isEmpty && res.root.isNone && res.unbound.isEmpty && res.different.isEmpty then
    logInfo summary
  else
    logError m!"{summary}\nfailed: {res.failed.toList.take 20}\ndifferent from Lean's term: {res.different.toList.take 20}\nunbound: {res.unbound.toList.take 20}\nfinal term: {res.root}"

end Lambda
