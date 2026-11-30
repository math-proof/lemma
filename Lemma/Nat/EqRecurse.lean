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
  {c n : Chapter2.Nat} :
-- imply
  recurse f c (n++) = f n (recurse f c n) := by
-- proof
  rfl


-- created on 2026-10-22
-- updated on 2026-11-29
