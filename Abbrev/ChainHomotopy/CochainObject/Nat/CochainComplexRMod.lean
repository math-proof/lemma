module
public import Abbrev.ChainHomotopy.ModuleCat.Nat.CochainComplexRMod
@[expose] public section


namespace ChainHomotopy

abbrev coboundaryMap {R : Type v} [Ring R] (C : CochainComplexRMod R) (n : ℕ) :
    cochainObject C n ⟶ cochainObject C (n + 1) :=
  C.d n (n + 1)

end ChainHomotopy
