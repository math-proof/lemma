module
public import Mathlib
public import Theorem.Rat.RothIntPolynomial.ne.Zero.of.IsAlgebraic
open MathlibExt.NumberTheory.RothAuxiliary Rat
open scoped Polynomial
public section


/--
[rothIntegralPolynomial_monic](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {α : ℝ}
-- given
  (hα : IsAlgebraic ℚ α) :
-- imply
  (rothIntegralPolynomial α).Monic := by
-- proof
  apply Polynomial.monic_integralNormalization
    (RothIntPolynomial.ne.Zero.of.IsAlgebraic hα)


-- created on 2026-10-21
-- updated on 2026-11-29
