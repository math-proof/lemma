module
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Theorem.Probability.Process.StochasticProcessTypes
public import Def.Probability.Process.StochasticProcessTypes
public import Instance.ClosedUnderAdd.Return_times
public import Instance.StochasticVec.VecMul
public import Instance.StochasticVec.Type.uniform_distribution
@[expose] public section


section

variable {S : Type u} [Fintype S]

instance [Nonempty S] : Nonempty (Simplex S) :=
  ⟨ofL1 (uniform_distribution (S := S)), by
    simpa [ofL1] using (uniform_distribution_stochastic (S := S))⟩

end
