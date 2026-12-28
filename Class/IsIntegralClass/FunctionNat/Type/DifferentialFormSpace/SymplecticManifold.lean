module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Ring.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms.Part2
public import Def.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part8
public import Structure.ChernConnection.Function.Function.Function.Type.Type.EqMul.EqMul.All_Eq_AddDel_Dbar.Type.Eq_Mul_Del.Eq_Del
public import Def.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler
@[expose] public section
open DifferentialFormSpace


/-- The symplectic class $[\omega] \in H^2(M, \mathbb{R})$ is integral and
nontrivial: no integer multiple $k\omega$ ($k \neq 0$) is exact. This is the
hypothesis of the Kodaira embedding theorem. -/
class IsIntegralClass
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF) where
  not_exact : ∀ (α : Ω 1), inst.d α ≠ S.ω
  smul_not_exact : ∀ (k : ℤ), k ≠ 0 → ∀ (α : Ω 1), inst.d α ≠ k • S.ω
