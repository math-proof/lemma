module
public import Def.Probability.Process.MarkovChain
@[expose] public section


namespace ProbabilityTheory.Kernel

section

variable {α : Type*} [MeasurableSpace α]

instance (κ : Kernel α α) [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (κ.comap_last n) :=
  IsMarkovKernel.comap κ (measurable_pi_apply _)

end

end ProbabilityTheory.Kernel
