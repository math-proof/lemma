module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Abbrev.Analysis.Section_2_1
public import Lemma.Nat.EqRecurseNat0
public import Lemma.Nat.EqRecurse
public import Lemma.Nat.EqAndAll_Eq.is.Eq_Recurse
open Chapter2 hiding Nat
open Chapter2.Nat
open Nat
public section


@[path]
private lemma main
  {f: Chapter2.Nat → Chapter2.Nat → Chapter2.Nat}
  {c: Chapter2.Nat} :
-- imply
  ∃! (a: Chapter2.Nat → Chapter2.Nat), a 0 = c ∧ ∀ n, a (n++) = f n (a n) := by
-- proof
    apply ExistsUnique.intro (recurse f c)
    ·
      constructor
      · exact EqRecurseNat0
      exact fun n ↦ EqRecurse
    intro a
    exact EqAndAll_Eq.is.Eq_Recurse.mp


-- created on 2026-10-22
-- updated on 2026-11-29
