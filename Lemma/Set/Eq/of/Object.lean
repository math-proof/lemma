module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Analysis.Section_3_1.Part2
public import Instance.NatCast.Nat
public import Instance.Coe.Nat.Nat
public import Instance.NatCast.Object
public import Instance.OfNat.Object.Type
public import Instance.Coe.Set.Set_Object
public import Instance.OfNat.Nat.Type
open Chapter3.SetTheory Chapter3.SetTheory.Set
public section


/--
[Chapter3.SetTheory.Set.coe_eq](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {X Y:Chapter3.Set}
-- given
  (h: (X: Object) = (Y: Object)) :
-- imply
  X = Y :=
-- proof
  set_to_object.inj' h


-- created on 2026-10-22
-- updated on 2026-11-30
