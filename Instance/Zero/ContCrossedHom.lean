module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part3
@[expose] public section


namespace GaloisCohomology.ContCrossedHom

section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace G] [TopologicalSpace A] [ContinuousAdd A] [ContinuousNeg A]

/-- Zero on `ContCrossedHom`. -/
instance : Zero (ContCrossedHom G A) := ⟨zero⟩

end

end GaloisCohomology.ContCrossedHom
