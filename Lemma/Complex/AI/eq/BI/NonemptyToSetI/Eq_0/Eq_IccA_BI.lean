import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3.Part2
open BoundedInterval
@[path]
private lemma main
  {I : BoundedInterval}
-- given
  (h₀ : I = Icc I.a I.b)
  (h_len : |I|ₗ = 0)
  (h_nonempty : I.toSet.Nonempty) :
-- imply
  I.a = I.b :=
-- proof
  eq_of_length_zero_of_Icc h₀ h_len h_nonempty


-- created on 2026-10-22
-- updated on 2026-12-31
