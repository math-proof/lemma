module
public import Def.NumberTheory.QuadraticForms.ThreeSquaresLegendreRecursion
public import Abbrev.Combinatorics.Enumerative.LuckyParkingFunctions
public import Def.Combinatorics.Enumerative.FaultFree3xnTiling.Part7
@[expose] public section


namespace MetaMathlibExt

abbrev r3legRepType (n : ℕ) :=
  {x : r3legIntVec // x ∈ r3legRep n}

abbrev r3legCone (p : ℕ) :=
  {w : r3legModVec p // r3legQ w = 0}

abbrev Marked (n : ℕ) := Σ _a : Park n, { i : Fin n // _a.1 i = i }

abbrev ff3FaultFreeEdgeMatchings (n : ℕ) :=
  {E : Finset (ff3Edge n) // ff3IsEdgeMatching E ∧ ff3CrossesEveryCut E}

abbrev r3legZeroProd (p : ℕ) :=
  {z : ZMod p × ZMod p // z.1 * z.2 = 0}

abbrev r3legIso (p : ℕ) :=
  {w : r3legModVec p // w ≠ 0 ∧ r3legQ w = 0}

end MetaMathlibExt
