module
public import Abbrev.Probability.Process.StochasticProcessTypes.Part3
@[expose] public section


instance uniform_distribution_stochastic {S : Type u} [Fintype S] [Nonempty S] :
    StochasticVec (S := S) uniform_distribution where
  nonneg s := by simp [uniform_distribution]
  rowsum := by
    simp [uniform_distribution, Finset.sum_const, Finset.card_univ]
