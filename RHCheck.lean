import Mathlib
import Main
import Lambda.Reader

/-!
`RH.lean` is one 1.2 GB term. Checking it as a single term needs more memory than a 16 GB
machine has, so this checks the same line lemma by lemma (see `#check_line_stepwise`).
-/

#check_line_stepwise "RH.lean"
