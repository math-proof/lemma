import Mathlib.Data.Matrix.Basic
import Class.Data.Set.Add
import Class.Data.Nat.GCD.Intfunc
import Theorem.Probability.Process.StochasticProcessTypes
import Def.Probability.Process.StochasticProcessTypes
import Instance.ClosedUnderAdd.Return_times
import Instance.StochasticVec.VecMul
import Instance.StochasticVec.Type.uniform_distribution
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Lp.PiLp
import Lemma.Matrix.L1Norm.eq.One.of.StochasticVec
import Mathlib.Topology.Instances.Matrix
import Def.Probability.Process.StochasticProcess
import Instance.Nonempty.Simplex
open scoped Matrix


@[path]
private lemma main
  [Fintype S]
  {P : Matrix S S ℝ} [RowStochastic P]
-- given
  (μ : Simplex S) :
-- imply
  (smat_as_operator P μ : l1Space S) = WithLp.toLp 1 ((WithLp.ofLp (μ : l1Space S)) ᵥ* P) :=
-- proof
  rfl

-- created on 2026-09-22
