module
public import Mathlib.Algebra.Lie.Semisimple.Defs
@[expose] public section


namespace MathlibExt.Algebra.Lie.LandmarkWanted

abbrev adoCommutatorIdeal
    {K G : Type*} [CommRing K] [LieRing G] [LieAlgebra K G]
    (I : LieIdeal K G) : LieIdeal K G :=
  ⁅(⊤ : LieIdeal K G), I⁆

end MathlibExt.Algebra.Lie.LandmarkWanted
