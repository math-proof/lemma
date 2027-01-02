module
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Def.Probability.Process.StochasticProcessTypes.Part2
public import Abbrev.Function_Real
@[expose] public section


instance uniform_distribution_stochastic {S : Type u} [Fintype S] [Nonempty S] :
    StochasticVec (S := S) uniform_distribution where
  nonneg s := by simp [uniform_distribution]
  rowsum := by
    simp [uniform_distribution, Finset.sum_const, Finset.card_univ]
