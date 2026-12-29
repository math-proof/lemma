module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part2
@[expose] public section


namespace GaloisCohomology.CrossedHom

section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Pointwise negation on `CrossedHom G A`. -/
instance : Neg (CrossedHom G A) := ⟨neg⟩

end

end GaloisCohomology.CrossedHom
