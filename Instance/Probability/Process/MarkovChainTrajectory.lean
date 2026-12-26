module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Order.Interval.Finset.Nat
public import Instance.IsMarkovKernel.ComapLast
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
public import Lemma.Random.Sum_ToReal.eq.One
public import Def.Probability.Process.MarkovChain.Part2
public import Instance.StochasticVec.InitVec
public import Instance.RowStochastic.KernelMat
public import Def.Probability.Process.MarkovChainTrajectory
public import Def.Probability.Process.MarkovChain

/-!
# Trajectory measure of a time-homogeneous Markov chain

Ported from rl-theory-in-lean `RLTheory/Probability/MarkovChain/Trajectory.lean`.
The path space is `ℕ → S` (rl's `X S n := S` is inlined as `fun _ => S`), the history-dependent
kernels are `M.kernel.comap_last n`, and the law of the whole path is Mathlib's Ionescu-Tulcea
`Kernel.trajMeasure` started from `M.init`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

universe u

namespace HomMarkovChainSpec

variable {S : Type u} [MeasurableSpace S]

instance (M : HomMarkovChainSpec S) (n : ℕ) : IsMarkovKernel (M.expand_kernel n) :=
  have := M.markov_kernel
  inferInstanceAs (IsMarkovKernel (M.kernel.comap_last n))

end HomMarkovChainSpec
