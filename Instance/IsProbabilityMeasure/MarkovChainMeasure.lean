module
public import Def.Probability.MarkovChainConstruction.Part2
@[expose] public section
open MeasureTheory ProbabilityTheory Kernel Set


section

variable {S : Type*} [MeasurableSpace S]
variable (κ : Kernel S S) [IsMarkovKernel κ] (μ : Measure S) [IsProbabilityMeasure μ]

/-- `markovChainMeasure κ μ` is a probability measure on path space. -/
instance markovChainMeasure.isProbabilityMeasure :
    IsProbabilityMeasure (markovChainMeasure κ μ) := by
  unfold markovChainMeasure; infer_instance

end
