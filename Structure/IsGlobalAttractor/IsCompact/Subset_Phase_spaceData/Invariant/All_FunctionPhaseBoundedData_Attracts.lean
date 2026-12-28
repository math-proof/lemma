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
@[expose] public section
open Matrix


universe u v
variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] {d m : ℕ}
structure IsGlobalAttractor (data : BoxedFiniteStateData S A d m) (Φ : ContinuousSemiflow (PhasePoint d m S)) (K : Set (PhasePoint d m S)) : Prop where
  compact : IsCompact K
  subset : K ⊆ phase_space data
  invariant : Φ.Invariant K
  attracts : ∀ B, PhaseBounded data B → Φ.Attracts B K
