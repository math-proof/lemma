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


@[path]
private lemma main
  {S : Type*} [Fintype S]
  {ν : S → ℝ}
-- given
  (hν : StochasticVec ν) :
-- imply
  RowStochastic (broadcast ν : Matrix S S ℝ) := by
-- proof
  constructor
  intro i
  convert hν
  funext j
  simp [broadcast]


-- created on 2026-09-24
