module
public import Theorem.Analysis.MeasureTheory.Section_1_1_1.Part13
public import Abbrev.Prop.SetEuclideanSpace'
@[expose] public section


/-- The elementary measure of a set, defined as the sum of volumes over a disjoint partition. -/
noncomputable abbrev IsElementary.measure {d:ℕ} {E: Set (EuclideanSpace' d)} (hE: IsElementary E) : ℝ
  := ∑ B ∈ hE.partition.choose, |B|ᵥ
