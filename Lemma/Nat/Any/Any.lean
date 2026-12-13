import Initialize.Tactic.Attr.Basic
open Bool


@[path]
private lemma main
  {m n : ℕ}
  {p : ℕ → Prop}
-- given
  (h : ∃ i < min m n, p i) :
-- imply
  ∃ i < m, p i := by
-- proof
  obtain ⟨i, hi, hp⟩ := h
  simp only [lt_min_iff] at hi
  exact ⟨i, hi.1, hp⟩

@[path]
private lemma exists_of_exists_apply
  {p : α → Prop}
  {f : β → α}
-- given
  (h : ∃ e, p (f e)) :
-- imply
  ∃ x, p x := by
-- proof
  let ⟨e, he⟩ := h
  exact ⟨f e, he⟩


-- created on 2026-09-27
-- updated on 2026-12-14
