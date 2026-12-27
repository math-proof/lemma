module
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
@[expose] public section


namespace Lec20TangentCone

/-- The coordinate ring of the linear tangent space at the closed point of a local ring,
namely the symmetric algebra on the cotangent space. -/
abbrev tangentSpaceRing (R : Type u) [CommRing R] [IsLocalRing R] : Type u :=
  SymmetricAlgebra (IsLocalRing.ResidueField R) (IsLocalRing.CotangentSpace R)

end Lec20TangentCone
