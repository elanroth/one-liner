import Lean
import Lambda.Format

/-!
# Generator

`lake exe gen SPEC [--stats] [--share] [--max-mb N] [--bind let|lemma]`

Reads a spec file, and for each theorem in it takes Lean's own proof term and inlines every
theorem that term cites, transitively, until nothing but definitions, inductive types and
axioms is left. The result is written as one line per theorem (see `Lambda.Format`).

Each cited theorem is bound once (`--bind let`, the default, or `--bind lemma` for a β-redex),
so a lemma used a thousand times is still written once.
`--stats` only measures. `--share` writes a repeated sub-term once (needed for the largest proofs). Theorems whose line exceeds `--max-mb` are measured but not written.
-/

open Lean Lambda

namespace OneLiner

abbrev Inst := Name × List Level

def isThm (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.thmInfo _) => true
  | _ => false

structure CollectSt where
  visited : Std.HashSet Expr := {}
  seen : Std.HashSet Inst := {}
  out : Array Inst := #[]

/-- All (theorem, universe levels) pairs an expression cites. -/
partial def collect (env : Environment) (e : Expr) : StateM CollectSt Unit := do
  match e with
  | .bvar _ | .sort _ | .lit _ | .fvar _ | .mvar _ => return
  | .const n ls =>
    if isThm env n then
      let st ← get
      unless st.seen.contains (n, ls) do
        set { st with seen := st.seen.insert (n, ls), out := st.out.push (n, ls) }
  | _ =>
    if (← get).visited.contains e then return
    modify fun st => { st with visited := st.visited.insert e }
    match e with
    | .app f a => collect env f; collect env a
    | .lam _ t b _ | .forallE _ t b _ => collect env t; collect env b
    | .letE _ t v b _ => collect env t; collect env v; collect env b
    | .mdata _ b | .proj _ _ b => collect env b
    | _ => return

def instTypeValue (env : Environment) (i : Inst) : Expr × Expr :=
  match env.find? i.1 with
  | some ci =>
    (ci.type.instantiateLevelParams ci.levelParams i.2,
     (ci.value? (allowOpaque := true)).get!.instantiateLevelParams ci.levelParams i.2)
  | none => (default, default)

def depsOf (env : Environment) (i : Inst) : Array Inst :=
  let (t, v) := instTypeValue env i
  ((collect env t *> collect env v).run {}).2.out

/-- Every theorem instance the root needs, dependencies first, root last. -/
def closure (env : Environment) (root : Inst) : Array Inst := Id.run do
  let mut seen : Std.HashSet Inst := {}
  let mut order : Array Inst := #[]
  let mut stack : Array (Inst × Array Inst × Nat) := #[(root, depsOf env root, 0)]
  seen := seen.insert root
  while !stack.isEmpty do
    let (i, deps, k) := stack.back!
    if h : k < deps.size then
      stack := stack.set! (stack.size - 1) (i, deps, k + 1)
      let d := deps[k]
      unless seen.contains d do
        seen := seen.insert d
        stack := stack.push (d, depsOf env d, 0)
    else
      stack := stack.pop
      order := order.push i
  return order

def digits (n : Nat) : Nat := (toString n).length

/-- Exact printed size in bytes. With `full`, cited theorems count as their inlined proofs. -/
partial def tsize (full : Option (Std.HashMap Inst Nat)) (e : Expr) :
    StateM (Std.HashMap Expr Nat) Nat := do
  match e with
  | .bvar i => return digits i
  | .const n ls =>
    match full with
    | some m => match m[(n, ls)]? with
      | some k => return k
      | none => return (constToken n ls).utf8ByteSize
    | none => return (constToken n ls).utf8ByteSize
  | .sort l => return 7 + (levelToStr l).utf8ByteSize
  | .lit (.natVal n) => return 1 + digits n
  | .lit (.strVal s) => return 1 + 2 * s.utf8ByteSize
  | _ =>
    if let some k := (← get)[e]? then return k
    let k ← (do
      match e with
      | .app .. =>
        let mut k := 2 + (← tsize full e.getAppFn)
        for a in e.getAppArgs do k := k + 1 + (← tsize full a)
        return k
      | .lam _ t b _ => return 6 + (← tsize full t) + (← tsize full b)
      | .forallE _ t b _ => return 7 + (← tsize full t) + (← tsize full b)
      | .letE _ t v b nondep =>
        return (if nondep then 11 else 10) + (← tsize full t) + (← tsize full v) + (← tsize full b)
      | .mdata d b => return 3 + (mdataToken d).utf8ByteSize + (← tsize full b)
      | .proj s i b => return 7 + (nameToStr s).utf8ByteSize + digits i + (← tsize full b)
      | _ => return 0 : StateM (Std.HashMap Expr Nat) Nat)
    modify (·.insert e k)
    return k

structure Out where
  /-- `none` only counts bytes. -/
  h : Option IO.FS.Handle
  buf : IO.Ref String
  written : IO.Ref Nat

def Out.flush (o : Out) : IO Unit := do
  let some h := o.h | return
  let b ← o.buf.swap ""
  o.written.modify (· + b.utf8ByteSize)
  h.putStr b

@[inline] def Out.put (o : Out) (s : String) : IO Unit := do
  match o.h with
  | none => o.written.modify (· + s.utf8ByteSize)
  | some _ =>
    o.buf.modify (· ++ s)
    if (← o.buf.get).utf8ByteSize > 4194304 then o.flush

partial def pr (o : Out) (e : Expr) : IO Unit := do
  match e with
  | .bvar i => o.put (toString i)
  | .const n ls => o.put (constToken n ls)
  | .sort l => o.put ("Sort.{" ++ levelToStr l ++ "}")
  | .lit (.natVal n) => o.put ("#" ++ toString n)
  | .lit (.strVal s) => o.put (strLitToken s)
  | .mdata d b => o.put ("(" ++ mdataToken d ++ " "); pr o b; o.put ")"
  | .app .. =>
    o.put "("
    pr o e.getAppFn
    for a in e.getAppArgs do
      o.put " "
      pr o a
    o.put ")"
  | .lam _ t b _ => o.put "(λ "; pr o t; o.put " "; pr o b; o.put ")"
  | .forallE _ t b _ => o.put "(∀ "; pr o t; o.put " "; pr o b; o.put ")"
  | .letE _ t v b nondep =>
    o.put (if nondep then "(have _ " else "(let _ "); pr o t; o.put " "; pr o v; o.put " "; pr o b; o.put ")"
  | .proj s i b => o.put ("(π " ++ nameToStr s ++ " " ++ toString i ++ " "); pr o b; o.put ")"
  | _ => throw (IO.userError "unexpected free variable or metavariable in a proof term")

/-! ### Writing repeated sub-terms once (`--share`)

Lean stores a term with identical sub-terms held once. Written as a plain tree, some proofs
would be astronomically long. With `--share`, a sub-term that occurs again is written `$n:term`
the first time and `$n` after that.

A sub-term that mentions an inlined lemma is only reused under the same number of binders,
because the reader turns lemma names into de Bruijn indices as it goes. -/

structure ShareSt where
  cnt : Std.HashMap (Expr × Nat) Nat := {}
  sens : Std.HashMap Expr Bool := {}
  weight : Std.HashMap Expr Nat := {}
  labels : Std.HashMap (Expr × Nat) Nat := {}
  next : Nat := 0

abbrev ShareM := StateT ShareSt IO

def isAtom : Expr → Bool
  | .app .. | .lam .. | .forallE .. | .letE .. | .mdata .. | .proj .. => false
  | _ => true

/-- Does the term mention an inlined lemma? -/
partial def sensOf (env : Environment) (e : Expr) : ShareM Bool := do
  if isAtom e then
    match e with
    | .const n _ => return isThm env n
    | _ => return false
  if let some b := (← get).sens[e]? then return b
  let b ← (do
    match e with
    | .app f a => return (← sensOf env f) || (← sensOf env a)
    | .lam _ t b _ | .forallE _ t b _ => return (← sensOf env t) || (← sensOf env b)
    | .letE _ t v b _ => return (← sensOf env t) || (← sensOf env v) || (← sensOf env b)
    | .mdata _ b | .proj _ _ b => sensOf env b
    | _ => return false : ShareM Bool)
  modify fun s => { s with sens := s.sens.insert e b }
  return b

/-- Rough printed size, capped; decides whether a label is worth its bytes. -/
partial def weightOf (e : Expr) : ShareM Nat := do
  match e with
  | .bvar _ => return 2
  | .const .. => return 10
  | .sort _ => return 8
  | .lit _ => return 4
  | _ =>
    if let some w := (← get).weight[e]? then return w
    let w ← (do
      match e with
      | .app f a => return 1 + (← weightOf f) + (← weightOf a)
      | .lam _ t b _ | .forallE _ t b _ => return 6 + (← weightOf t) + (← weightOf b)
      | .letE _ t v b _ => return 10 + (← weightOf t) + (← weightOf v) + (← weightOf b)
      | .mdata _ b | .proj _ _ b => return 8 + (← weightOf b)
      | _ => return 1 : ShareM Nat)
    let w := min w 64
    modify fun s => { s with weight := s.weight.insert e w }
    return w

def keyOf (env : Environment) (e : Expr) (d : Nat) : ShareM (Expr × Nat) := do
  return (e, if (← sensOf env e) then d + 1 else 0)

partial def countRefs (env : Environment) (e : Expr) (d : Nat) : ShareM Unit := do
  if isAtom e then return
  let k ← keyOf env e d
  match (← get).cnt[k]? with
  | some c => modify fun s => { s with cnt := s.cnt.insert k (c + 1) }
  | none =>
    modify fun s => { s with cnt := s.cnt.insert k 1 }
    match e with
    | .app f a => countRefs env f d; countRefs env a d
    | .lam _ t b _ | .forallE _ t b _ => countRefs env t d; countRefs env b (d + 1)
    | .letE _ t v b _ => countRefs env t d; countRefs env v d; countRefs env b (d + 1)
    | .mdata _ b | .proj _ _ b => countRefs env b d
    | _ => return

def worth (k : Expr × Nat) : ShareM Bool := do
  return (← get).cnt[k]?.getD 0 ≥ 2 && (← weightOf k.1) ≥ 14

partial def prS (env : Environment) (o : Out) (e : Expr) (d : Nat) : ShareM Unit := do
  if isAtom e then
    pr o e
    return
  let k ← keyOf env e d
  if let some n := (← get).labels[k]? then
    o.put ("$" ++ toString n)
    return
  if (← worth k) then
    let n := (← get).next
    modify fun s => { s with labels := s.labels.insert k n, next := n + 1 }
    o.put ("$" ++ toString n ++ ":")
  match e with
  | .app .. =>
    let mut f := e
    let mut args : Array Expr := #[]
    repeat
      args := args.push f.appArg!
      f := f.appFn!
      if !f.isApp then break
      let kf ← keyOf env f d
      if (← get).labels.contains kf || (← worth kf) then break
    o.put "("
    prS env o f d
    for a in args.reverse do
      o.put " "
      prS env o a d
    o.put ")"
  | .lam _ t b _ => o.put "(λ "; prS env o t d; o.put " "; prS env o b (d + 1); o.put ")"
  | .forallE _ t b _ => o.put "(∀ "; prS env o t d; o.put " "; prS env o b (d + 1); o.put ")"
  | .letE _ t v b nondep =>
    o.put (if nondep then "(have _ " else "(let _ ")
    prS env o t d; o.put " "; prS env o v d; o.put " "; prS env o b (d + 1); o.put ")"
  | .mdata m b => o.put ("(" ++ mdataToken m ++ " "); prS env o b d; o.put ")"
  | .proj sn i b => o.put ("(π " ++ nameToStr sn ++ " " ++ toString i ++ " "); prS env o b d; o.put ")"
  | _ => pr o e

/-- Writes the whole line: one binding per lemma, then the root proof. -/
def writeLine (env : Environment) (order : Array Inst) (root : Inst) (bind : String) (share : Bool)
    (o : Out) : IO Unit := do
  for i in order do
    let (t, v) := instTypeValue env i
    let go : ShareM Unit := do
      if share then
        if i != root then countRefs env t 0
        countRefs env v 0
      let p (e : Expr) : ShareM Unit := if share then prS env o e 0 else pr o e
      if i == root then p v
      else
        o.put ("(" ++ bind ++ " " ++ constToken i.1 i.2 ++ " ")
        p t
        o.put " "
        p v
        o.put " "
    discard <| go.run {}
  o.put ("".pushn ')' (order.size - 1))

structure Entry where
  name : String
  src : Name
  statement : String

structure Spec where
  imports : Array String := #[]
  file : String := "Line.lean"
  entries : Array Entry := #[]

def parseSpec (text : String) : Spec := Id.run do
  let mut spec : Spec := {}
  let mut cur : Option Entry := none
  for line in text.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.isEmpty || line.startsWith "--" then continue
    let some idx := (line.splitOn ": ").head?.map (·.length) | continue
    let key := (line.take idx).trimAscii.toString
    let val := (line.drop (idx + 2)).trimAscii.toString
    match key with
    | "imports" => spec := { spec with imports := (val.splitOn " ").toArray.filter (!·.isEmpty) }
    | "file" => spec := { spec with file := val }
    | "name" =>
      if let some e := cur then spec := { spec with entries := spec.entries.push e }
      cur := some { name := val, src := .anonymous, statement := "" }
    | "from" => cur := cur.map fun e => { e with src := val.toName }
    | "statement" => cur := cur.map fun e => { e with statement := val }
    | _ => pure ()
  if let some e := cur then spec := { spec with entries := spec.entries.push e }
  return spec

def fixed1 (n unit : Nat) : String :=
  let t := n * 10 / unit
  s!"{t / 10}.{t % 10}"

def human (n : Nat) : String :=
  if n < 1024 then s!"{n} B"
  else if n < 1024 * 1024 then fixed1 n 1024 ++ " KB"
  else if n < 1024 * 1024 * 1024 then fixed1 n (1024 * 1024) ++ " MB"
  else fixed1 n (1024 * 1024 * 1024) ++ " GB"

def sci (n : Nat) : String :=
  let d := digits n
  if d ≤ 15 then human n else
    let lead := toString (n / 10 ^ (d - 3))
    s!"{(lead.take 1).toString}.{(lead.drop 1).toString} × 10^{d - 1} bytes"

structure Stats where
  lemmas : Nat
  lineBytes : Nat
  fullBytes : Nat
  biggest : Nat
  biggestName : String
  /-- Length with repeated sub-terms written once, when `--share` is on. -/
  sharedBytes : Option Nat := none

/-- Measures the line for `root`, and writes it when `out` is given. -/
def emit (env : Environment) (root : Inst) (out : Option Out) (maxBytes : Nat) (bind : String)
    (share : Bool) : IO (Stats × Bool) := do
  let order := closure env root
  let mut full : Std.HashMap Inst Nat := {}
  let mut line := 0
  let mut biggest := 0
  let mut biggestName := ""
  let mut sizes : Array Nat := #[]
  -- pass 1: measure
  for i in order do
    let (t, v) := instTypeValue env i
    let ((ts, vs), _) := (do return (← tsize none t, ← tsize none v) : StateM _ _).run {}
    let (fs, _) := (tsize (some full) v).run {}
    full := full.insert i fs
    if i == root then
      line := line + vs
    else
      let tok := (constToken i.1 i.2).utf8ByteSize
      let k := (bind.utf8ByteSize + 2) + tok + 1 + ts + 1 + vs + 1 + 1
      line := line + k
      if k > biggest then
        biggest := k
        biggestName := constToken i.1 i.2
    sizes := sizes.push vs
  let mut stats : Stats :=
    { lemmas := order.size - 1, lineBytes := line, fullBytes := full[root]!, biggest, biggestName }
  if share then
    let dry : Out := { h := none, buf := ← IO.mkRef "", written := ← IO.mkRef 0 }
    writeLine env order root bind true dry
    stats := { stats with sharedBytes := some (← dry.written.get) }
  let some o := out | return (stats, false)
  if stats.sharedBytes.getD line > maxBytes then return (stats, false)
  writeLine env order root bind share o
  return (stats, true)

end OneLiner

open OneLiner in
def main (args : List String) : IO UInt32 := do
  let statsOnly := args.contains "--stats"
  let share := args.contains "--share"
  let maxMb : Nat := match args.dropWhile (· != "--max-mb") with
    | _ :: n :: _ => n.toNat!
    | _ => 4096
  let bind : String := match args.dropWhile (· != "--bind") with
    | _ :: b :: _ => b
    | _ => "let"
  let args := args.filter fun a => a != bind && a != toString maxMb
  let some specPath := args.find? (!·.startsWith "--") | do
    IO.eprintln "usage: gen SPEC [--stats] [--max-mb N] [--bind let|lemma]"; return 1
  let spec := parseSpec (← IO.FS.readFile specPath)
  initSearchPath (← findSysroot)
  let env ← importModules (spec.imports.map fun m => { module := m.toName }) {} (trustLevel := 1024)
  IO.eprintln s!"loaded {spec.imports}"
  let out ← if statsOnly then pure none else do
    let h ← IO.FS.Handle.mk spec.file .write
    pure (some ({ h := some h, buf := ← IO.mkRef "", written := ← IO.mkRef 0 } : Out))
  if let some o := out then
    o.put ("import " ++ "\nimport ".intercalate (spec.imports.toList ++ ["Lambda.Reader"]) ++ "\n\n")
    o.put "/-!\nEach theorem below is proved by one term on one line. The term cites no theorem:\n"
    o.put "every lemma it needs is spelled out inside it, down to definitions and axioms.\n"
    o.put "Generated by `lake exe gen`; the format is described in `Lambda/Format.lean`.\n-/\n\n"
    o.put "set_option linter.all false\nset_option maxRecDepth 100000000\nset_option maxHeartbeats 0\n\n"
  for e in spec.entries do
    let some ci := env.find? e.src | do
      IO.eprintln s!"unknown theorem {e.src}"; return 1
    let root : Inst := (e.src, ci.levelParams.map mkLevelParam)
    let univ := if ci.levelParams.isEmpty then "" else
      ".{" ++ ", ".intercalate (ci.levelParams.map nameToStr) ++ "}"
    if let some o := out then
      o.flush
    let before ← match out with
      | some o => o.written.get
      | none => pure 0
    if let some o := out then
      o.put s!"theorem {e.name}{univ} : {e.statement} := λ% "
    let headBytes := s!"theorem {e.name}{univ} : {e.statement} := λ% ".utf8ByteSize
    let (st, wrote) ← emit env root out (maxMb * 1024 * 1024) bind share
    if let some o := out then
      if wrote then
        o.put s!"\n#lemma_free {e.name}\n\n"
        o.flush
        let after ← o.written.get
        let actual := after - before - headBytes - s!"\n#lemma_free {e.name}\n\n".utf8ByteSize
        if actual != st.sharedBytes.getD st.lineBytes then
          IO.eprintln s!"warning: predicted {st.sharedBytes.getD st.lineBytes} bytes, wrote {actual}"
      else
        o.put s!"sorry -- not written: the line would be {human (st.sharedBytes.getD st.lineBytes)}\n\n"
    IO.println s!"{e.name} (from {e.src})"
    IO.println s!"  lemmas inlined      : {st.lemmas}"
    match st.sharedBytes with
    | none =>
      IO.println s!"  line length         : {st.lineBytes} bytes ({human st.lineBytes}){if wrote then "" else "  [not written]"}"
    | some sb =>
      IO.println s!"  line length         : {sb} bytes ({human sb}){if wrote then "" else "  [not written]"}"
      IO.println s!"  as a plain tree     : {sci st.lineBytes}"
    IO.println s!"  largest single lemma: {sci st.biggest} as a tree ({(st.biggestName.take 80).toString})"
    IO.println s!"  with no sharing     : {sci st.fullBytes}"
  if let some o := out then o.flush
  return 0
