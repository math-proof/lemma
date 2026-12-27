module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Structure.v1.Atlas.GeometryOfManifolds.code.ConnectionsCurvature.Part7
public import Structure.v1.Atlas.GeometryOfManifolds.code.AdvancedKahler
@[expose] public section
open DifferentialFormSpace


/-- A $2$-form $\omega$ is a Kähler form if it is closed ($d\omega = 0$) and
nondegenerate ($X \mapsto \iota_X \omega$ is injective). -/
class IsKahlerForm
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (ω : Ω 2) : Prop where
  closed : inst.d ω = 0
  nondegenerate : Function.Injective (fun (X : VF) => inst.ι X ω)
