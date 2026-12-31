import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part2
open BoundedInterval
@[path]
private lemma main
  {I J : BoundedInterval}
-- given
  (h₀ : I.toSet.Nonempty)
  (h₁ : J.toSet.Nonempty)
  (h_eq : I.toSet = J.toSet) :
-- imply
  I = J :=
-- proof
  BoundedInterval.toSet_injective_of_nonempty h₀ h₁ h_eq


-- created on 2026-10-22
-- updated on 2026-12-31
