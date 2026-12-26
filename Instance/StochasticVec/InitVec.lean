module
public import Class.Probability.Process.StochasticProcessTypes
public import Def.Probability.Process.MarkovChain.Part2
@[expose] public section


namespace HomMarkovChainSpec

section

variable {S : Type u} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

instance (M : HomMarkovChainSpec S) : StochasticVec M.init_vec where
  nonneg _ := ENNReal.toReal_nonneg
  rowsum := Random.Sum_ToReal.eq.One

end

end HomMarkovChainSpec
