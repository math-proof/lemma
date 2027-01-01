module
public import Mathlib
public import Def.OeisA108081.Prop.ListBool.ListBool
public import Def.OeisA108081.SetListBool.Nat
public import Def.OeisA108081.SetListBool.Nat.Nat
@[expose] public section


namespace OeisA108081

def CanonicalPairs (m : ℕ) : Set (List Bool × List Bool) :=
  {ps | BitBalanced ps.1 ∧ BitBalanced ps.2 ∧
    ps.1.length + ps.2.length = 2 * m ∧
    (ps.1 = [] ∨ ps.1.head? = some false) ∧
    (ps.2 = [] ∨ ps.2.getLast? = some false) ∧
    FirstCrossingPrefix (ps.1 ++ [false, false, false] ++ ps.2) ps.1}

def BadPairs (j : ℕ) : Set (List Bool × List Bool) :=
  ⋃ r : Fin (j + 1),
    {qt : List Bool × List Bool | qt.1 ∈ PrefixBits r ∧
      qt.2 ∈ WeightBits (2 * (j - r) - 3) (j - r) ∧ 3 ≤ j - r}

end OeisA108081
