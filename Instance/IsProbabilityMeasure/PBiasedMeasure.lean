module
public import Def.v1.Atlas.BooleanFunctions.code.PBiased.Part2
@[expose] public section
open MeasureTheory Measure PMF


namespace BooleanFourier

instance pBiasedMeasure.instIsProbabilityMeasure (n : ℕ) (p : NNReal) (hp : p ≤ 1) :
    IsProbabilityMeasure (pBiasedMeasure n p hp) :=
  Measure.pi.instIsProbabilityMeasure _

end BooleanFourier
