module
public import Def.Dynamics.MarkovDecisionProcess.Part2
@[expose] public section
open MeasureTheory ProbabilityTheory


namespace MDPSpec

section

variable {S : Type u} {A : Type v} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [MeasurableSingletonClass S]

instance (pi : S → ProbabilityMeasure A) : IsMarkovKernel (pi_kernel₁ pi) :=
  inferInstanceAs (IsMarkovKernel ((pi_kernel pi).comap Prod.snd measurable_snd))

end

end MDPSpec
