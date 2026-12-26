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
public import Mathlib.Topology.Instances.Matrix
open scoped Matrix
open WithLp PiLp
public section


@[path]
private lemma main
  [Fintype S]
-- given
  (P : Matrix S S ℝ) :
-- imply
  Continuous fun v : l1Space S => ofL1 (WithLp.ofLp v ᵥ* P) := by
-- proof
  apply (continuous_toLp (p := (1 : ENNReal)) (β := fun _ : S => ℝ)).comp
  apply (Continuous.matrix_vecMul continuous_id continuous_const).comp
  apply continuous_ofLp (p := (1 : ENNReal)) (β := fun _ : S => ℝ)


-- created on 2026-09-22
-- updated on 2026-11-30
