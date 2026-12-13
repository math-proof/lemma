import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {A : Set α}
  {f g : α → Prop}
-- given
  (h : (∃ x ∈ A, g x) ∨ ∃ x ∈ A, f x) :
-- imply
  ∃ x ∈ A, g x ∨ f x := by
-- proof
  obtain ⟨x, hx, hg⟩ | ⟨x, hx, hf⟩ := h
  ·
    exact ⟨x, hx, Or.inl hg⟩
  ·
    exact ⟨x, hx, Or.inr hf⟩

@[path]
private lemma exists_mem_or_mem_of_exists_or_exists
  {A : Set α}
  {f g : α → Prop}
-- given
  (h : (∃ x ∈ A, g x) ∨ ∃ x ∈ A, f x) :
-- imply
  ∃ x ∈ A, g x ∨ f x := by
-- proof
  obtain ⟨x, hx, hg⟩ | ⟨x, hx, hf⟩ := h
  ·
    exact ⟨x, hx, Or.inl hg⟩
  ·
    exact ⟨x, hx, Or.inr hf⟩

@[path]
private lemma exists_mem_or_of_exists_or_exists
  {A : Set α}
  {p q : α → Prop}
-- given
  (h : (∃ x ∈ A, p x) ∨ (∃ x ∈ A, q x)) :
-- imply
  ∃ x ∈ A, p x ∨ q x := by
-- proof
  obtain ⟨x, hx, hx'⟩ | ⟨x, hx, hx'⟩ := h
  · exact ⟨x, hx, Or.inl hx'⟩
  · exact ⟨x, hx, Or.inr hx'⟩


-- created on 2020-02-19
-- updated on 2026-12-14
