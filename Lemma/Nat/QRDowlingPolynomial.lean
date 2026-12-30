module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.QRDowlingPolynomial
open scoped BigOperators
open MetaMathlibExt
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[qrDowlingNumber_eq_sum](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/QRDowlingPolynomial.lean)
-/
@[path]
private lemma main
  [Semiring R]
  {W : ℕ → ℕ → R}
  {n : ℕ} :
-- imply
  qrDowlingNumber W n = ∑ k ∈ Finset.range (n + 1), W n k := by
-- proof
  rw [qrDowlingNumber, qrDowlingPolynomial, Polynomial.eval_finsetSum]
  simp


-- created on 2026-10-20
-- updated on 2026-12-30