module
public import Mathlib
public import Lemma.Rat.NatDegreeRothIntPolynomial.Gt_0.of.IsAlgebraic
open scoped Polynomial
open MathlibExt.NumberTheory.RothAuxiliary Rat
public section


/--
[rothIntegralPolynomial_natDegree_pos](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/NumberTheory/RothAuxiliary.lean)
-/
@[path]
private lemma main
  {α : ℝ}
-- given
  (hα : IsAlgebraic ℚ α) :
-- imply
  0 < (rothIntegralPolynomial α).natDegree := by
-- proof
  simpa [rothIntegralPolynomial] using
    NatDegreeRothIntPolynomial.Gt_0.of.IsAlgebraic hα


-- created on 2026-10-21
