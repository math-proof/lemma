module
public import Initialize.Tactic.Attr.Basic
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


public section

@[path]
private lemma main
  {S : Type*} [Fintype S]
-- given
  (a b : S → ℝ) :
-- imply
  ofL1 (a - b) = ofL1 a - ofL1 b := by
-- proof
  ext
  simp [ofL1, sub_eq_add_neg]


-- created on 2026-09-22
