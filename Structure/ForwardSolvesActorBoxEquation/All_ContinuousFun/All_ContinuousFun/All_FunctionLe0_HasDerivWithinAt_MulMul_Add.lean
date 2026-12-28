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
public import Def.Dynamics.ActorCritic.Part3
public import Structure.IsGlobalAttractor.IsCompact.Subset_Phase_spaceData.Invariant.All_FunctionPhaseBoundedData_Attracts
public import Structure.SolvesActorBoxEquation.All_ContinuousFun.All_ContinuousFun.All_HasDerivAt_MulMul_Add
@[expose] public section
open Matrix


universe u v
structure ForwardSolvesActorBoxEquation {d : ℕ} (r : ℝ) (θ h : ℝ → EuclideanVec d) : Prop where
  cont_theta : ∀ j, Continuous fun t => θ t j
  cont_h : ∀ j, Continuous fun t => h t j
  hasDeriv : ∀ t j, 0 ≤ t → HasDerivWithinAt (fun s => θ s j) ((r - θ t j) * (r + θ t j) * h t j) (Set.Ici t) t
