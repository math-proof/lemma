module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Abbrev.Analysis.Section_2_1
open Chapter2 hiding Nat
open Chapter2.Nat
public section


@[path]
private lemma main
  {f: Chapter2.Nat → Chapter2.Nat → Chapter2.Nat}
  {c: Chapter2.Nat} :
-- imply
  Chapter2.Nat.recurse f c 0 = c := by
-- proof
  rfl


-- created on 2026-10-22
-- updated on 2026-11-29
