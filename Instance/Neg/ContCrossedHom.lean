module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part3
@[expose] public section


namespace GaloisCohomology.ContCrossedHom

section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]
    [TopologicalSpace G] [TopologicalSpace A] [ContinuousAdd A] [ContinuousNeg A]

/-- Pointwise negation on `ContCrossedHom`. -/
instance : Neg (ContCrossedHom G A) := ⟨neg⟩

end

end GaloisCohomology.ContCrossedHom
