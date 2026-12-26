module
public import Abbrev.v1.Atlas.AlgebraicGeometryI.code.ZariskiCotangentSpace.Part2
@[expose] public section


section

variable (R : Type u) [CommRing R] [IsLocalRing R]

open IsLocalRing in
/-- Residue-field module structure on the Zariski tangent space. -/
noncomputable instance ZariskiTangentSpace.instModule :
    Module (ResidueField R) (ZariskiTangentSpace R) :=
  inferInstance

end
