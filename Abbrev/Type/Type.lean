module
public import Mathlib
public import Instance.v1.Atlas.NumberTheoryI.code.FractionalIdeals
public import Instance.v1.Atlas.AlgebraicGeometryI.code.ZariskiCotangentSpace
@[expose] public section


noncomputable abbrev IdealClassGroup (A : Type*) [CommRing A] [IsDomain A] : Type _ := ClassGroup A


noncomputable abbrev PicardGroup (A : Type*) [CommRing A] [IsDomain A] : Type _ := IdealClassGroup A

open IsLocalRing in
/-- The Zariski tangent space, defined as the residue-field dual of the
Zariski cotangent space; equivalently, derivations `R → k`. -/
abbrev ZariskiTangentSpace (R : Type u) [CommRing R] [IsLocalRing R] : Type u :=
  Module.Dual (ResidueField R) (ZariskiCotangentSpace R)

/-- The *absolute Galois group* $\mathrm{Gal}(\bar k/k)$ of a field $k$, realized as $k$-algebra
automorphisms of an algebraic closure of $k$. -/
abbrev AbsGaloisGroup (k : Type*) [Field k] :=
  AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k
