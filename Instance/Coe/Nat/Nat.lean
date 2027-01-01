module
public import Mathlib
public import Def.Analysis.Section_3_1
public import Abbrev.Set.Set.Function_Prop
public import Instance.Inter.Set
public import Instance.SDiff.Set
public import Abbrev.Set.Set.All_ImpAnd
public import Abbrev.Chapter3.Set
@[expose] public section


namespace Chapter3

section

variable [SetTheory]

instance SetTheory.Set.toNat : Coe Nat ℕ where
  coe n := nat_equiv.symm n

end

end Chapter3
