import Initialize.Tactic.Attr.Basic
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Matrix.Basic
import Class.Data.Set.Add
import Class.Data.Nat.GCD.Intfunc
import Theorem.Probability.Process.StochasticProcessTypes
import Def.Probability.Process.StochasticProcessTypes
import Instance.ClosedUnderAdd.Return_times
import Instance.StochasticVec.VecMul
import Instance.StochasticVec.Type.uniform_distribution
open scoped Matrix


@[path]
private lemma main
  {S : Type*} [Fintype S]
  {ν : S → ℝ}
-- given
  (v : S → ℝ) :
-- imply
  v ᵥ* broadcast ν = fun j => (∑ i, v i) * ν j := by
-- proof
  funext j
  simp [broadcast, Matrix.vecMul, Finset.sum_mul, dotProduct]


-- created on 2026-09-19
-- updated on 2026-10-26
