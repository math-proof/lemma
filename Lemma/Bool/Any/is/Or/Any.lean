import Lemma.Set.Any.ou.Any.Any
open Bool Set


@[path]
private lemma main
  {A : Set α}
  {f c : α → Prop} :
-- imply
  (∃ x ∈ A, f x) ↔ (∃ x ∈ A ∩ {x | c x}, f x) ∨ ∃ x ∈ A \ {x | c x}, f x := by
-- proof
  refine ⟨Any.ou.Any.Any.split, ?_⟩
  rintro (⟨x, hx, hf⟩ | ⟨x, hx, hf⟩)
  ·
    exact ⟨x, hx.1, hf⟩
  ·
    exact ⟨x, hx.1, hf⟩

@[path]
private lemma split
  {A : Set α}
  {f c : α → Prop} :
-- imply
  (∃ x ∈ A, f x) ↔ (∃ x ∈ A ∩ {x | c x}, f x) ∨ ∃ x ∈ A \ {x | c x}, f x := by
-- proof
  refine ⟨Any.ou.Any.Any.split, ?_⟩
  rintro (⟨x, hx, hf⟩ | ⟨x, hx, hf⟩)
  ·
    exact ⟨x, hx.1, hf⟩
  ·
    exact ⟨x, hx.1, hf⟩


-- created on 2023-10-22
-- updated on 2026-12-15
