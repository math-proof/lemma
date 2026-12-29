module
public import Def.v1.Atlas.ArithmeticGeometry.code.GaloisCohomology.Part2
@[expose] public section


namespace GaloisCohomology.CrossedHom

section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Pointwise addition on `CrossedHom G A`. -/
instance : Add (CrossedHom G A) := ⟨add⟩

end

end GaloisCohomology.CrossedHom
