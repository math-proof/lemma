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
import Class.Probability.Process.StochasticProcessTypes.Part4
open scoped Matrix


@[path]
private lemma main
  {S : Type*} [Fintype S] [DecidableEq S]
  {μ : S → ℝ} [StochasticVec μ]
  {P : Matrix S S ℝ} [RowStochastic P]
-- given
  (h₀ : Stationary μ P)
  {n : ℕ} :
-- imply
  Stationary μ (P ^ n) := by
-- proof
  constructor
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, h₀.stationary]


-- created on 2026-09-19
-- updated on 2026-10-26
