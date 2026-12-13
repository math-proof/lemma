import Initialize.Tactic.Attr.Basic
open Bool


@[path]
private lemma main
  {A B : Set α}
  {f : α → Prop}
-- given
  (h : (∃ x ∈ A, f x) ∨ ∃ x ∈ B, f x) :
-- imply
  ∃ x ∈ A ∪ B, f x := by
-- proof
  obtain ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩ := h
  ·
    exact ⟨x, Or.inl hx, hf⟩
  ·
    exact ⟨x, Or.inr hx, hf⟩


-- created on 2020-02-18
-- updated on 2026-12-14
