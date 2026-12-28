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
public import Structure.ContinuousSemiflow.FunctionRealFunction.All_EqToFun0.All_ImpLe0_Imp_All_EqToFunS.All_FunctionLe0_ContinuousToFun.All_ContinuousFun_ToFun

@[expose] public section

open Matrix

universe u v

/-!
# Boxed actor-critic phase space: model data, semiflows, attractors and the Level 1 equations

Ported from `DynsysFormalization/Basic.lean` and `DynsysFormalization/Level1/{ActorBox,Critic,Simplex}.lean`
(Notes on Dynamical Systems for Actor-Critic Learning, `formalization/`).

Actor parameters live in `EuclideanVec d` (source: `ActorVec d = Fin d → ℝ`, whose
`actorDistance` is exactly the Euclidean distance), critic parameters in `EuclideanVec m`
(source: `CriticVec m`), state laws are plain vectors `S → ℝ` over a finite state type
(source: `StateLaw n = Fin n → ℝ`).

Basic:
* `BoxedFiniteStateData S A d m`: scalars `rTheta, tau, lambdaC, delta`, reward and features
  (source: `BoxedFiniteStateData`, dimensions/scalars merged from `Level1Dims`, `Level1Scalars`).
* `PhasePoint d m S`, `phase_space data`, `absorbing_set data rW`, `phase_norm`, `PhaseBounded`.
* `ContinuousSemiflow α` with `.Invariant`, `.Attracts`, `.Absorbs`, and `IsGlobalAttractor`.
  Forward invariance is Mathlib's `IsForwardInvariant Φ.toFun K` and the attractor candidate is
  Mathlib's `omegaLimit Filter.atTop Φ.toFun K` (source: `omegaLimitSet`, `tailImage`), so no
  local copies of those notions are kept. `ContinuousSemiflow` itself stays local: Mathlib's
  `Flow` needs an additive monoid acting everywhere with joint continuity, while the source
  semiflow only acts for `t ≥ 0` and is continuous separately in `t` and `x`.

Level 1:
* `actor_box d r`, `actor_box_projection r θ`, `SolvesActorBoxEquation`,
  `ForwardSolvesActorBoxEquation`, `scalar_integrating_factor`.
* `critic_radius`, `IsValidCriticRadius`, `critic_quadratic_form`, `critic_velocity`,
  `ForwardUniformCriticCoercive`, `ForwardUniformCriticDriftBound`, `SolvesCriticEquation`,
  `ForwardSolvesCriticEquation`, `critic_ball_entry_time`.
* `ForwardSolvesStateEquation δ Q θ μ` and `SolvesStateEquation δ Q θ μ`: `δ μ' = μ Q_{θ(t)}`
  (source: stated coordinatewise there; here in vector form via `hasDerivWithinAt_pi`).
-/


-- invariant set: T(t) K = K for t ≥ 0 (source: `Invariant`)
def ContinuousSemiflow.Invariant {α : Type u} [TopologicalSpace α] (Φ : ContinuousSemiflow α) (K : Set α) : Prop :=
  ∀ t, 0 ≤ t → Φ.toFun t '' K = K

-- A attracts B (source: `Attracts`)
def ContinuousSemiflow.Attracts {α : Type u} [TopologicalSpace α] (Φ : ContinuousSemiflow α) (B K : Set α) : Prop :=
  ∀ U, IsOpen U → K ⊆ U → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ x ∈ B, Φ.toFun t x ∈ U

section

variable {S : Type u} {A : Type v} [Fintype S] [Fintype A] {d m : ℕ}

-- K absorbs every phase-bounded set (source: `Absorbs`)
def ContinuousSemiflow.Absorbs (data : BoxedFiniteStateData S A d m) (Φ : ContinuousSemiflow (PhasePoint d m S)) (K : Set (PhasePoint d m S)) : Prop :=
  ∀ B, PhaseBounded data B → ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → ∀ x ∈ B, Φ.toFun t x ∈ K

end
