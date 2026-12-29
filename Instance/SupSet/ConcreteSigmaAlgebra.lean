module
public import Def.Analysis.MeasureTheory.Section_1_4_2.Part5
@[expose] public section


/-- Definition 1.4.14 (Generation of σ-algebras) -/
instance ConcreteSigmaAlgebra.instSupSet {X:Type*} : SupSet (ConcreteSigmaAlgebra X) :=
  {
      sSup S := ConcreteSigmaAlgebra.generated_by (⋃ B ∈ S, B.measurableSets)
  }
