module
public import Mathlib.Data.Matrix.Basic
public import Class.Data.Set.Add
public import Class.Data.Nat.GCD.Intfunc
public import Theorem.Probability.Process.StochasticProcessTypes
public import Def.Probability.Process.StochasticProcessTypes
public import Instance.ClosedUnderAdd.Return_times
public import Instance.StochasticVec.VecMul
public import Instance.StochasticVec.Type.uniform_distribution
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Lemma.Matrix.L1Norm.eq.One.of.StochasticVec
public import Mathlib.Topology.Instances.Matrix
public import Def.Probability.Process.StochasticProcess
public import Instance.Nonempty.Simplex
open WithLp PiLp Metric
public section


@[path]
private lemma main
  [Fintype S] :
-- imply
  (Simplex S) ⊆ closedBall (0 : l1Space S) 1 := by
-- proof
  intro x hx
  have hx' : StochasticVec (WithLp.ofLp x) := hx
  have : ‖x‖ = ∑ s, |WithLp.ofLp x s| := (by simpa using (PiLp.norm_eq_sum (f := x)) : ‖x‖ = ∑ s, |WithLp.ofLp x s|)
  have hsum : ∑ s, |WithLp.ofLp x s| = ∑ s, WithLp.ofLp x s := by
    apply Finset.sum_congr rfl
    intro s _
    exact abs_of_nonneg (hx'.nonneg s)
  have : ‖x‖ = 1 := by
    rw [this, hsum, hx'.rowsum]
  simp [this]


-- created on 2026-09-19
