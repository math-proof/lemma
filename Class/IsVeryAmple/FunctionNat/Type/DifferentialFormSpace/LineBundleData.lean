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
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler
public import Class.IsKahlerForm.FunctionNat.Type.DifferentialFormSpace.Nat2
@[expose] public section
open DifferentialFormSpace


/-- A line bundle is very ample if its global sections separate points,
giving an embedding into projective space; the curvature is still positive
and there exist nontrivial sections distinguishing points. -/
class IsVeryAmple
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (L : LineBundleData (inst := inst)) : Prop where
  sections_give_embedding : Function.Injective (fun (X : VF) => inst.ι X L.curvature)
  has_sections : ∃ (s₁ s₂ : Ω 0), s₁ ≠ s₂ ∧ inst.d s₁ ≠ inst.d s₂
