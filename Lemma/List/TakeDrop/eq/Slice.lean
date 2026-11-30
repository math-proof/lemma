module
public import Initialize.Tactic.Attr.Basic
public import Def.Data.List.List.Basic
public import Theorem.Nat.EqSubAdd
open Nat
public section


@[path]
private lemma main
-- given
  (s : List α) :
-- imply
  (s.drop i).take d = s.slice i (i + d) := by
-- proof
  unfold List.slice List.array_slice Function.comp
  rw [EqSubAdd.left]


-- created on 2025-06-18
-- updated on 2026-11-29
