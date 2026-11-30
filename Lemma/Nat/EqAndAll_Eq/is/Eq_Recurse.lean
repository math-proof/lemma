module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Abbrev.Analysis.Section_2_1
public import Lemma.Nat.All.of.All_Nat_induction
public import Lemma.Nat.EqRecurse
public import Lemma.Nat.EqRecurseNat0
open Chapter2 hiding Nat
open Chapter2.Nat
open Nat
public section


@[path]
private lemma main
  {f: Chapter2.Nat → Chapter2.Nat → Chapter2.Nat}
  {c: Chapter2.Nat}
  {a: Chapter2.Nat → Chapter2.Nat} :
-- imply
  (a 0 = c ∧ ∀ n, a (n++) = f n (a n)) ↔ a = recurse f c := by
-- proof
    constructor
    ·
      intro ⟨h0, hsucc⟩
      apply funext
      apply All.of.All_Nat_induction
      · exact h0
      intro n hn
      rw [hsucc n, EqRecurse, hn]
    intro h
    rw [h]
    constructor
    · exact EqRecurseNat0
    exact fun n ↦ EqRecurse


-- created on 2026-10-22
-- updated on 2026-11-29
