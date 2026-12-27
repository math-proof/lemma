module
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Derivation.Basic
@[expose] public section


namespace ZariskiCotangentSpace

/-- The Zariski tangent space at a point, defined as the space of `k`-derivations from the
local ring `R` to its residue field (Definition 35, Lecture 18). -/
abbrev tangentSpace (k : Type*) [Field k] (R : Type*) [CommRing R] [IsLocalRing R] [Algebra k R] : Type _ := Derivation k R (IsLocalRing.ResidueField R)

end ZariskiCotangentSpace
