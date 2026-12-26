module
public import Def.Dynamics.MarkovDecisionProcess.Part3
@[expose] public section
open MeasureTheory ProbabilityTheory


namespace MDPSpec

section

variable {S : Type u} {A : Type v} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [MeasurableSingletonClass S]
variable [Countable A] [MeasurableSingletonClass A] (M : MDPSpec S A)

instance : IsMarkovKernel M.transition_kernel :=
  ⟨fun sa => (M.P sa).prop⟩

end

end MDPSpec
