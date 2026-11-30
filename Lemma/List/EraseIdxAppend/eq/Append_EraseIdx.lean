module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Nat.AddAdd
open Nat
public section


@[path]
private lemma main
-- given
  (a b : List α)
  (i : ℕ):
-- imply
  (a ++ b).eraseIdx (a.length + i) = a ++ b.eraseIdx i := by
-- proof
  grind


-- created on 2025-06-09
-- updated on 2026-11-29
