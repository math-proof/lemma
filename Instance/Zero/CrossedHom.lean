module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part2
@[expose] public section


namespace GaloisCohomology.CrossedHom

section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The zero element of `CrossedHom G A`. -/
instance : Zero (CrossedHom G A) := ⟨zero⟩

end

end GaloisCohomology.CrossedHom
