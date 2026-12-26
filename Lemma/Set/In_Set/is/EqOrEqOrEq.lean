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
public import Lemma.Set.In_Set.is.Eq
public import Lemma.Set.In_Union.is.InOrIn
open Chapter3.SetTheory.Set Chapter3.SetTheory Set
public section


/--
[Chapter3.SetTheory.Set.mem_triple](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {x a b c:Object} :
-- imply
  x ∈ ({a,b,c}:Chapter3.Set) ↔ (x = a ∨ x = b ∨ x = c) := by
-- proof
    simp [Insert.insert, In_Union.is.InOrIn, In_Set.is.Eq]


-- created on 2026-10-22
-- updated on 2026-11-30
