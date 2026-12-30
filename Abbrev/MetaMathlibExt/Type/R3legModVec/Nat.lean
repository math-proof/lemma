module
public import Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion
@[expose] public section


namespace MetaMathlibExt

abbrev r3legPlane (p : ℕ) (x : r3legModVec p) :=
  {w : r3legModVec p // r3legB w x = 0}

abbrev r3legOrthCone (p : ℕ) (x : r3legModVec p) :=
  {w : r3legModVec p // r3legQ w = 0 ∧ r3legB w x = 0}

end MetaMathlibExt
