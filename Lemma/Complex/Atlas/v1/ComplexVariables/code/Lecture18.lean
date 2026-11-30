module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
open MeasureTheory Real Complex Set
open scoped Topology
public section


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
-- updated on 2026-11-29
