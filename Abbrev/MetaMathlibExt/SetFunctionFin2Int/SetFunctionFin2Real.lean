module
public import Abbrev.Geometry.Convex.PickTheorem
@[expose] public section


namespace MetaMathlibExt

abbrev pickLatticePoints (K : Set (Fin 2 → ℝ)) : Set (Fin 2 → ℤ) :=
  pickCast ⁻¹' K

end MetaMathlibExt
