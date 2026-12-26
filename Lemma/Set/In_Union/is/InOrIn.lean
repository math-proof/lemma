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
open Chapter3.SetTheory.Set Chapter3.SetTheory
public section


/--
[Chapter3.SetTheory.Set.mem_union](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {x:Object}
  {X Y:Chapter3.Set} :
-- imply
  x ∈ (X ∪ Y) ↔ (x ∈ X ∨ x ∈ Y) :=
-- proof
  union_pair_axiom X Y x


-- created on 2026-10-22
-- updated on 2026-11-30
