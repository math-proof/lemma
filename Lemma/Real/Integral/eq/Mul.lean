import Instance.MeasureTheory.Integral.IntervalIntegral.Integrals.Part4
open MeasureTheory


/--
attribute generated:
- [path](?lemma=Real.Integral.eq.Mul)
- [comm](?lemma=Real.Mul.eq.Integral)
-/
@[path, comm]
private lemma main
  {h : ℝ}
  {f : ℝ → ℝ} :
-- imply
  ∫ x : ℝ, h * f x = h * ∫ x : ℝ, f x :=
-- proof
  integral_const_mul h f


-- created on 2023-03-27
