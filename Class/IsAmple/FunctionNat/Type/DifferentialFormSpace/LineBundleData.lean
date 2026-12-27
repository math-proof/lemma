module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler
public import Class.IsKahlerForm.FunctionNat.Type.DifferentialFormSpace.Nat2
public import Class.IsVeryAmple.FunctionNat.Type.DifferentialFormSpace.LineBundleData
@[expose] public section
open DifferentialFormSpace


/-- A line bundle $L$ is ample if its curvature form is nondegenerate, i.e.
$X \mapsto \iota_X R^\nabla$ is injective. Geometrically this expresses
positivity of $c_1(L)$. -/
class IsAmple
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (L : LineBundleData (inst := inst)) : Prop where
  positive_curvature : Function.Injective (fun (X : VF) => inst.ι X L.curvature)
