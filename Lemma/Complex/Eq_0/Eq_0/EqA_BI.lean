import Initialize.Tactic.Attr.Basic
import Theorem.Analysis.MeasureTheory.Section_1_1_3.Part2
open BoundedInterval
@[path]
private lemma main
  {f : ℝ → ℝ}
  {I : BoundedInterval}
  {R : ℝ}
-- given
  (h_eq : I.a = I.b)
  (h_len : |I|ₗ = 0)
  (h₀ : riemann_integral_eq f I R) :
-- imply
  R = 0 :=
-- proof
  riemann_integral_eq_zero_of_zero_length h_eq h_len h₀


-- created on 2026-10-22
-- updated on 2026-12-31
