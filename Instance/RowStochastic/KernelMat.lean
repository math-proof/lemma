module
public import Class.Probability.Process.StochasticProcessTypes.Part2
public import Def.Probability.Process.MarkovChain.Part2
@[expose] public section


namespace HomMarkovChainSpec

section

variable {S : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

instance (M : HomMarkovChainSpec S) : RowStochastic M.kernel_mat where
  stochastic s :=
    have := M.markov_kernel
    { nonneg := fun _ => ENNReal.toReal_nonneg
      rowsum := Random.Sum_ToReal.eq.One (μ := M.kernel s) }

end

end HomMarkovChainSpec
