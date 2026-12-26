module
public import Mathlib
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
public import Instance.LE.Nat
@[expose] public section

namespace Chapter2

instance Nat.decidableRel : DecidableRel (· ≤ · : Nat → Nat → Prop) := Nat.decLe

end Chapter2
