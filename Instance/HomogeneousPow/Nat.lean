module
public import Mathlib
public import Instance.Analysis.Section_2_2_api
public import Abbrev.Nat.Nat.Nat
@[expose] public section


namespace Chapter2

instance Nat.instPow : HomogeneousPow Nat where
  pow := Nat.pow

end Chapter2
