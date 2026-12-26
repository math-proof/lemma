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
public import Lemma.Set.IffSubsetAllIn
open Chapter3.SetTheory.Set Chapter3.SetTheory Set
public section


/--
[Chapter3.SetTheory.Set.subset_trans](https://github.com/teorth/analysis/blob/main/Analysis/Section_3_1.lean)
-/
@[path]
private lemma main
  [Chapter3.SetTheory]
  {A B C:Chapter3.Set}
-- given
  (hAB:A ⊆ B)
  (hBC:B ⊆ C) :
-- imply
  A ⊆ C := by
-- proof
    -- This proof is written to follow the structure of the original text.
    rw [IffSubsetAllIn]
    intro x hx
    rw [IffSubsetAllIn] at hAB
    apply hAB x at hx
    apply hBC x at hx
    assumption


-- created on 2026-10-22
-- updated on 2026-11-30
