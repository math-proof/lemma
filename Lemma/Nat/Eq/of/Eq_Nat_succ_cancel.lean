module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Abbrev.Analysis.Section_2_1
open Chapter2 hiding Nat
open Chapter2.Nat
public section


@[path]
private lemma main
  {n m:Chapter2.Nat}
-- given
  (hnm: n++ = m++) :
-- imply
  n = m := by
-- proof
    injection hnm


-- created on 2026-10-22
-- updated on 2026-11-29
