module
public import Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion
@[expose] public section


namespace MetaMathlibExt

abbrev r3legRepType (n : ℕ) :=
  {x : r3legIntVec // x ∈ r3legRep n}

end MetaMathlibExt
