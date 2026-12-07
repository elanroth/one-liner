import Lean

/-!
# The one-line term format

A proof is written as a single lambda term on a single line.

```
term ::= N                      bound variable (de Bruijn index)
       | Name | Name.{l,…}      constant, or a lemma bound by an enclosing `let`
       | Sort.{l}               universe
       | (f a b …)              application
       | (λ T b)                lambda, binder type T
       | (∀ T b)                dependent function type
       | (let Name T v b)       `Name : T := v` in scope in b
       | (have Name T v b)      the same, marked as Lean marks a `have`
       | (lemma Name T v b)     short for `((λ T b) v)`, the bound variable called `Name` in b
       | (@[k=v;…] e)           e with an annotation Lean attached (no logical content)
       | $n:term                term, remembered as number n
       | $n                     the term last remembered as number n, again
       | (π Name i e)           i-th field of a structure value
       | #N                     natural number literal
       | %hex                   string literal (UTF-8 bytes in hex)
```

Universe levels are `0`, `3`, `u`, `u+2`, `max{a,b}`, `imax{a,b}`.
-/

open Lean

namespace Lambda

def specialChar (c : Char) : Bool :=
  c.isWhitespace || c == '(' || c == ')' || c == '.' || c == '{' || c == '}' || c == ','
    || c == '"' || c == '«' || c == '»' || c == '#' || c == '%' || c == ';' || c == '='
    || c == '[' || c == ']' || c == '@' || c == ':' || c == '$'

def escComponent (s : String) : String :=
  if s.isEmpty || s.any specialChar || (s.front.isDigit) then "«" ++ s ++ "»" else s

def nameToStr : Name → String
  | .anonymous => "«»"
  | .str .anonymous s => escComponent s
  | .str p s => nameToStr p ++ "." ++ escComponent s
  | .num .anonymous n => "«»." ++ toString n
  | .num p n => nameToStr p ++ "." ++ toString n

def keywords : List String := ["λ", "∀", "let", "have", "lemma", "π", "Sort"]

partial def levelToStr (l : Level) : String :=
  let base := l.getLevelOffset
  let k := l.getOffset
  let b : String := match base with
    | .zero => ""
    | .max a b => "max{" ++ levelToStr a ++ "," ++ levelToStr b ++ "}"
    | .imax a b => "imax{" ++ levelToStr a ++ "," ++ levelToStr b ++ "}"
    | .param n => nameToStr n
    | _ => "?"
  if b.isEmpty then toString k else if k == 0 then b else b ++ "+" ++ toString k

def levelsToStr (ls : List Level) : String :=
  if ls.isEmpty then "" else ".{" ++ ",".intercalate (ls.map levelToStr) ++ "}"

/-- The token for a constant at given universe levels. Also the name a lemma is bound under. -/
def constToken (n : Name) (ls : List Level) : String :=
  let s := nameToStr n
  (if keywords.contains s then "«" ++ s ++ "»" else s) ++ levelsToStr ls

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def strLitToken (s : String) : String := Id.run do
  let mut out := "%"
  for b in s.toUTF8 do
    out := out.push (hexDigit (b.toNat / 16)) |>.push (hexDigit (b.toNat % 16))
  return out

def dataValueToStr : DataValue → String
  | .ofString v => "s" ++ (strLitToken v).drop 1
  | .ofBool v => if v then "b1" else "b0"
  | .ofName v => "n" ++ nameToStr v
  | .ofNat v => "#" ++ toString v
  | .ofInt v => "i" ++ toString v
  | .ofSyntax _ => "x"

/-- The token for an annotation node. -/
def mdataToken (d : MData) : String :=
  "@[" ++ ";".intercalate (d.entries.map fun (k, v) => nameToStr k ++ "=" ++ dataValueToStr v) ++ "]"

end Lambda
