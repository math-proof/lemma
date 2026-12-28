module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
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
public import Abbrev.Analysis.InnerProductSpace.EuclideanVec
public import Def.Dynamics.ActorCritic.Part2
public import Structure.PhaseBounded.Subset_Phase_spaceData.Any_AndLe0_All_LeNorm12
@[expose] public section
open Matrix


universe u v
structure ContinuousSemiflow (α : Type u) [TopologicalSpace α] where
  toFun : ℝ → α → α
  map_zero' : ∀ x, toFun 0 x = x
  map_add' : ∀ t s, 0 ≤ t → 0 ≤ s → ∀ x, toFun (t + s) x = toFun t (toFun s x)
  continuous_apply : ∀ t, 0 ≤ t → Continuous (toFun t)
  continuous_trajectory : ∀ x, Continuous fun t => toFun t x
