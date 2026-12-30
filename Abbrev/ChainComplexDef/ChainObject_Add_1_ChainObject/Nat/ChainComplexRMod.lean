module
public import Abbrev.ChainComplexDef.ModuleCat.Nat.ChainComplexRMod
@[expose] public section


namespace ChainComplexDef

abbrev boundaryMap {R : Type v} [Ring R] (C : ChainComplexRMod R) (n : ℕ) :
    chainObject C (n + 1) ⟶ chainObject C n :=
  C.d (n + 1) n

end ChainComplexDef
