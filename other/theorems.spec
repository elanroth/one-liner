imports: Mathlib
file: other/OneLiner.lean

name: infinitude_of_primes
from: Nat.exists_infinite_primes
statement: ∀ n : ℕ, ∃ p, n ≤ p ∧ Nat.Prime p

name: sqrt_two_irrational
from: irrational_sqrt_two
statement: Irrational (Real.sqrt 2)

name: quadratic_reciprocity
from: legendreSym.quadratic_reciprocity
statement: ∀ (p q : ℕ) [Fact (Nat.Prime p)] [Fact (Nat.Prime q)], p ≠ 2 → q ≠ 2 → p ≠ q → legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2))

name: four_squares
from: Nat.sum_four_squares
statement: ∀ n : ℕ, ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n
