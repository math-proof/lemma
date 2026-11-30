module
public import Initialize.Tactic.Attr.Basic
public import Lemma.Bool.Any.is.NotAll_Not
open Bool
public section


@[path, comm]
private lemma main
-- given
  (p : α → Prop) :
-- imply
  (¬∀ x : α, p x) ↔ ∃ x : α, ¬p x := by
-- proof
  rw [Any.is.NotAll_Not]
  simp


-- created on 2024-07-01
-- updated on 2026-11-29
