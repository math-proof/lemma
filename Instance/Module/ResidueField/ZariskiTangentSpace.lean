module
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.LinearAlgebra.Dual.Defs
public import Instance.v1.Atlas.AlgebraicGeometryI.code.ZariskiCotangentSpace
public import Abbrev.Type.Type
@[expose] public section


section

variable (R : Type u) [CommRing R] [IsLocalRing R]

open IsLocalRing in
/-- Residue-field module structure on the Zariski tangent space. -/
noncomputable instance ZariskiTangentSpace.instModule :
    Module (ResidueField R) (ZariskiTangentSpace R) :=
  inferInstance

end
