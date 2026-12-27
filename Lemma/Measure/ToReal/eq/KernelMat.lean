import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Order.Interval.Finset.Nat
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
import Lemma.Random.Sum_ToReal.eq.One
import Def.Probability.Process.MarkovChain.Part2
import Instance.StochasticVec.InitVec
import Instance.RowStochastic.KernelMat
open MeasureTheory ProbabilityTheory


@[path]
private lemma main
  [MeasurableSpace S]
-- given
  (M : HomMarkovChainSpec S)
  (s s' : S) :
-- imply
  (M.kernel s {s'}).toReal = M.kernel_mat s s' := by
-- proof
  rfl


-- created on 2026-09-26
