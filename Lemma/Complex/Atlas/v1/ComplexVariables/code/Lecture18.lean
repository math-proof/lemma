module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
open MeasureTheory Real Complex Set
open scoped Topology
public section


/--
[Complex.betaIntegral_eq_Gamma_mul_div_Lecture18](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture18.lean)
-/
@[path]
private lemma main
  {z w : ℂ}
-- given
  (hz : 0 < z.re)
  (hw : 0 < w.re) :
-- imply
  Complex.betaIntegral z w = Complex.Gamma z * Complex.Gamma w / Complex.Gamma (z + w) := by
-- proof
  apply Complex.betaIntegral_eq_Gamma_mul_div z w hz hw


-- created on 2026-10-23
-- updated on 2026-12-22
