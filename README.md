# one-liner

A one-line proof of the Riemann Hypothesis, in Lean 4.

```lean
theorem riemann_hypothesis : RiemannHypothesis := λ% (let Nat.le.brecOn (∀ Nat (∀ $0:(∀ Nat (∀ (Nat.le 1 0) Sort.{0})) (∀ Nat (∀ $1:(Nat.le 2 0) … 1.3 GB more …
```

The line is 1,300,241,964 bytes long. That is too long for a git repo, so it is a download:
[RH.lean.gz](https://github.com/elanroth/one-liner/releases/download/v1/RH.lean.gz) (272 MB).

## What the line is

Lean's proof term for the Riemann Hypothesis, with each of the 142,155 lemmas it depends on
written out inside it. It cites no theorem: only definitions and Lean's three standard axioms.
`Lambda/Format.lean` describes the notation.

## Checking it

```bash
git clone https://github.com/elanroth/one-liner && cd one-liner
curl -LO https://github.com/elanroth/one-liner/releases/download/v1/RH.lean.gz && gunzip RH.lean.gz
lake exe cache get
lake build Main Lambda:shared
ulimit -s 65520 && lake env lean --tstack=4000000 --load-dynlib=.lake/build/lib/liboneliner_Lambda.dylib RHCheck.lean
```

`lake build` compiles the proof the line was made from, which takes an hour or two. The last
command takes 20 to 30 minutes and 6 GB of memory (on Linux the library ends in `.so`). It reads
the line one lemma at a time: it confirms each lemma's statement and proof term are the ones Lean
holds for that theorem, that it cites only lemmas written earlier in the line, and that Lean's
kernel accepts it. The kernel has not checked the line as one single term; that needs more than
16 GB of memory.

## Other proofs

`other/OneLiner.lean` holds four smaller one-line proofs, made the same way from Mathlib. They
are short enough to sit in the repo, and for Lean's kernel to check each as one single term:
`lake build OneLiner`.

| theorem | lemmas written out | line length |
|---|---|---|
| Infinitude of primes | 1,358 | 2.0 MB |
| √2 is irrational | 2,596 | 3.6 MB |
| Lagrange's four squares | 5,432 | 7.4 MB |
| Quadratic reciprocity | 6,999 | 9.7 MB |

## Files

- `RH.lean` (the download) — the line.
- `Lambda/`, `RHCheck.lean` — the reader for the notation, and the checker.
- `Gen.lean`, `rh.spec` — the generator. `lake exe gen rh.spec --share` writes the line again.
- `other/` — the four smaller proofs, and the list they are generated from.

## Credits

- The proof is Levent Alpöge's, with Claude ([remark](https://alpo.ge/remark.pdf)).
- The line is generated from [lsernau/grh-lean](https://github.com/lsernau/grh-lean), a shorter
  Lean version of that proof by Luke Sernau and colleagues at Anthropic, with Claude.
- [Lean 4](https://github.com/leanprover/lean4) and
  [Mathlib](https://github.com/leanprover-community/mathlib4).
- This repo was made with the help of Claude.

Apache 2.0. See `LICENSE` and `NOTICE`.
