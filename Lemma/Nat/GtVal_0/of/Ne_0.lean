module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.Gt_0
public import Lemma.Nat.Gt_0.of.Ne_0
open Nat
public section


@[path]
private lemma main
  {n : Fin m}
-- given
  (h : n ≠ ⟨0, Gt_0 n⟩) :
-- imply
  n.val > 0 := by
-- proof
  suffices n.val ≠ 0 by
    exact Gt_0.of.Ne_0 this
  intro hval
  apply h
  ext
  assumption


-- created on 2025-10-05
-- updated on 2026-11-29
