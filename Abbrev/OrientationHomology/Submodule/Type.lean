module
public import Mathlib
@[expose] public section


namespace OrientationHomology

/-- The submodule `R[2] := {r ∈ R : 2r = 0}` of `2`-torsion elements of `R`. -/
abbrev twoTorsion (R : Type) [CommRing R] : Submodule R R :=
  Submodule.torsionBy R R (2 : R)

end OrientationHomology
