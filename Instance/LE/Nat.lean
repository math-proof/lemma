module
public import Mathlib
public import Abbrev.Analysis.Section_2_1
public import Abbrev.Analysis.Section_2_1_api
public import Def.Analysis.Section_2_2
@[expose] public section

namespace Chapter2

/-- Definition 2.2.11 (Ordering of the natural numbers).
    This defines the {kw (of := «term_≤_»)}`≤` notation on the natural numbers. -/
instance Nat.instLE : LE Nat where
  le n m := ∃ a:Nat, m = n + a

end Chapter2
