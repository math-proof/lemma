module
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter5.InfoTheory.Part2
@[expose] public section
open MeasureTheory InformationTheory Real


namespace InfoTheory

/-- The uniform Boolean measure `μ_Bool` is a probability measure. -/
instance μ_Bool_prob : IsProbabilityMeasure μ_Bool := by
  constructor
  simp [μ_Bool, Measure.uniformOfFinset_apply, ENNReal.div_self]

end InfoTheory
