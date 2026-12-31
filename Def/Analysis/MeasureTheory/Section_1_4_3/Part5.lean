module
public import Def.Analysis.MeasureTheory.Section_1_4_2.Part8
public import Instance.Zero.CountablyAdditiveMeasure
public import Instance.Add.CountablyAdditiveMeasure
public import Instance.AddCommMonoid.CountablyAdditiveMeasure
open MeasureTheory


@[expose] public section

/-- Convert a countably additive measure on a concrete σ-algebra to a `MeasureTheory.Measure`. -/
noncomputable def CountablyAdditiveMeasure.toMeasure {X : Type*} {B : ConcreteSigmaAlgebra X}
    (μ : CountablyAdditiveMeasure B) : @Measure X B.measurableSpace := by
  letI : MeasurableSpace X := B.measurableSpace
  refine Measure.ofMeasurable (fun s _ => (μ.measure s).toENNReal) ?_ ?_
  · simp [μ.measure_empty]
  · intro f hf hd
    have hd' : Set.univ.PairwiseDisjoint f := by
      intro x _ y _ hxy
      exact hd hxy
    have hadd := μ.measure_countable_additive f hf hd'
    rw [hadd]
    -- upstream gap: `EReal.toENNReal` preserves countable sums of nonnegative `EReal` terms
    sorry

noncomputable def FinitelyAdditiveMeasure.isCountablyAdditive.toMeasure {X:Type*} {B: ConcreteBooleanAlgebra X} {μ: FinitelyAdditiveMeasure B} (h: μ.isCountablyAdditive) :
  @Measure X h.1.toSigmaAlgebra.measurableSpace := h.toCountablyAdditive.toMeasure

noncomputable def EuclideanSpace'.lebesgueMeasure (d:ℕ) := (FinitelyAdditiveMeasure.lebesgue_isCountablyAdditive d).toMeasure

noncomputable def EuclideanSpace'.borelMeasure (d:ℕ) := ((FinitelyAdditiveMeasure.lebesgue_isCountablyAdditive d).toCountablyAdditive.restrict_alg (BorelSigmaAlgebra.le_LebesgueSigmaAlgebra d)).toMeasure

def Measure.equiv {X:Type*} {M M' : MeasurableSpace X} (μ: @Measure X M) (μ': @Measure X M') : Prop := M = M' ∧ ∀ E, M.MeasurableSet' E → μ E = μ' E

