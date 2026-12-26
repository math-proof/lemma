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
public import Lemma.Set.Eq.of.All_In
public import Lemma.Set.In_Set.is.EqOrEqOrEq
public import Lemma.Set.In_Union.is.InOrIn
public import Lemma.Set.In_Set.is.EqOrEq
open Chapter3.SetTheory.Set Chapter3.SetTheory Set
public section


/--
[Chapter3.SetTheory.Set.pair_union_pair](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {a b c:Object} :
-- imply
  ({a,b}:Chapter3.Set) ∪ {b,c} = {a,b,c} := by
-- proof
    apply Eq.of.All_In; intro; simp only [In_Union.is.InOrIn, In_Set.is.EqOrEq, In_Set.is.EqOrEqOrEq]; tauto


-- created on 2026-10-22
-- updated on 2026-11-30
