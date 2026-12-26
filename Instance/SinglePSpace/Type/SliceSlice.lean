module
public import Lemma.Random.SinglePSpacePiGet_Slice_Get.All_Measurable.All_Measurable
public import Class.Probability.Process.DiscreteHMM
@[expose] public section
open MeasureTheory


section

variable {Ω Y X : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  [CountableMeasure Y] [CountableMeasure X]
  [Countable Y] [MeasurableSingletonClass Y] [Countable X] [MeasurableSingletonClass X]
  {π : Measure Ω} [IsProbabilityMeasure π] {x : ℕ → Ω → X} {y : ℕ → Ω → Y}

instance [h : IsDiscreteHMM π x y] (n m : ℤ) : SinglePSpace π (x[:n], y[:m]) :=
  Random.SinglePSpacePiGet_Slice_Get.All_Measurable.All_Measurable h.measurable_x h.measurable_y

end
