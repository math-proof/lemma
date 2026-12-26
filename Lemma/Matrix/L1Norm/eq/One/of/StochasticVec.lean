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
open NNReal WithLp
public section


@[path]
private lemma main
  [Fintype S]
  {x : S → ℝ}
-- given
  (hx : StochasticVec x) :
-- imply
  ‖ofL1 x‖ = 1 := by
-- proof
  have hnorm : ‖ofL1 x‖ = ∑ s, |WithLp.ofLp (ofL1 x) s| := by
    simpa using (PiLp.norm_eq_sum (f := ofL1 x))
  rw [hnorm]
  have : WithLp.ofLp (ofL1 x) = x := by
    simp [ofL1]
  simp [this]
  have hsum : ∑ s, |x s| = ∑ s, x s := by
    apply Finset.sum_congr rfl
    intro s _
    rw [abs_of_nonneg (hx.nonneg s)]
  rw [hsum, hx.rowsum]


-- created on 2026-09-19
