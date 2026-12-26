import Class.Probability.Rv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Conditional
import Class.Probability.JointRv
import Instance.AsPathRV.Function.Type.Type
import Instance.AsPathRV.FunctionNatFunction.Type.FunctionNat
open MeasureTheory


/--
Path of a process with a.e. measurable coordinates is a.e. measurable (product σ-algebra).

Not an `instance`: synthesizing `IsProbabilityMeasure π` via `PSpace` would otherwise loop
through a metavariable process `X`.

Formerly `PSpace.of_process_path` in `Syntax/Probability/JointRv/Part6.lean`.
-/
@[path]
private lemma main
  [MeasurableSpace Ω] [MeasurableSpace α]
  {π : Measure Ω} {X : ℕ → Ω → α}
-- given
  (h : ∀ t, PSpace π (X t)) :
-- imply
  PSpace π (AsPathRV.path X) :=
-- proof
  {
    toIsProbabilityMeasure := (h 0).toIsProbabilityMeasure
    aemeasurable := (aemeasurable_pi_iff (μ := π)).2 fun t ↦ (h t).aemeasurable
  }

-- created on 2026-10-16
-- updated on 2026-12-12
