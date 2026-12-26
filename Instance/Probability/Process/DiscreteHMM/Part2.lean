module
public import Lemma.Random.SinglePSpacePiGet_Slice_Get.All_Measurable.All_Measurable
public import Lemma.Random.SinglePSpacePi
public import Lemma.Random.SinglePSpacePi.Measurable
public import Def.Probability.Process.HiddenMarkovSequence.Part2
public import Theorem.Probability.Process.DiscreteHMM.Part2
public import Instance.SinglePSpace.Type.SliceSlice
public import Instance.SinglePSpace.Type.JointRandomSymbolGet_Slice
open MeasureTheory
public section


section

variable {Ω Y X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [CountableMeasure Y] [CountableMeasure X]
  [Countable Y] [MeasurableSingletonClass Y] [Countable X] [MeasurableSingletonClass X]
  {π : Measure Ω} [IsProbabilityMeasure π] {x : ℕ → Ω → X} {y : ℕ → Ω → Y}

-- y-only `SinglePSpace` instances: `x` cannot be inferred from them, so they are scoped and only
-- active after `open IsDiscreteHMM` (Lean then finds `x` from the hypothesis `h : IsDiscreteHMM π x y`).

end
