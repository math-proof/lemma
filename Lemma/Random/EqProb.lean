import Lemma.Measure.EqRnDeriv_Count
import Syntax.Term.Var
import Theorem.Probability.JointRv.AsRV
import Syntax.Term.Expect_Cond_AndEqS
import Syntax.Term.Expect_Cond_Joint
import Syntax.Term.Expect_Cond_Eq
import Initialize.Tactic.Attr.Basic
open MeasureTheory Measure


/--
Over a `CountableMeasure` alphabet, the canonical density of a random variable at a point is the
measure of the corresponding event:
`ℙ(x = «\sf{x}») = π {ω | x ω = «\sf{x}»}`.
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [CountableMeasure α] [Countable α] [MeasurableSingletonClass α]
  {π : Measure Ω} {x : Ω → α} [h : SinglePSpace π x]
-- given
  («\sf{x}» : α) :
-- imply
  ℙ[π](x = «\sf{x}») = π (x ⁻¹' {«\sf{x}»}) := by
-- proof
  unfold Measure.prob
  rw [CountableMeasure.measure_eq_count, EqRnDeriv_Count (μ := π.map x) «\sf{x}»,
    Measure.map_apply_of_aemeasurable h.aemeasurable (measurableSet_singleton «\sf{x}»)]


-- created on 2026-10-02
-- updated on 2026-11-17
