module
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Abbrev.Probability.Process.StochasticProcessTypes.Part2
public import Class.RowStochastic.Type.Fintype.Matrix
public import Class.StochasticIrreducible.Type.Fintype.DecidableEq.Matrix.RowStochastic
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
