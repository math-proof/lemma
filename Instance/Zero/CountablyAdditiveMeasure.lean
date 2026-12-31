module
public import Def.Analysis.MeasureTheory.Section_1_4_2.Part8
public import Def.Analysis.MeasureTheory.Section_1_4_3.Part4


public section

noncomputable instance CountablyAdditiveMeasure.instZero {X:Type*} (B: ConcreteSigmaAlgebra X) : Zero (CountablyAdditiveMeasure B) :=
  {
    zero := {
      toFinitelyAdditiveMeasure := 0
      measure_countable_additive := fun _ _ _ => tsum_zero.symm
    }
  }
