import Initialize.Tactic.Attr.Basic
import Theorem.Data.Set.Sets


@[path]
private lemma main
  [Preorder α]
  [Add α]
  [AddLeftMono α]
  [AddRightMono α]
  [AddLeftStrictMono α]
  [AddRightStrictMono α]
  {x a b : α}
-- given
  (h : x ∈ Ico a b)
  (t : α) :
-- imply
  x + t ∈ Ico (a + t) (b + t) := by
-- proof
  exact ⟨add_le_add_left h.1 t, add_lt_add_left h.2 t⟩


-- created on 2025-08-02
-- updated on 2026-12-07
