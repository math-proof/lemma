module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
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
