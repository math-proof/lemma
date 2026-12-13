import Initialize.Tactic.Attr.Basic


@[path]
private lemma given
  {f : ℤ → Prop}
-- given
  (h : ∃ i, f (-i)) :
-- imply
  ∃ i, f i := by
-- proof
  obtain ⟨i, hf⟩ := h
  exact ⟨-i, hf⟩

@[path]
private lemma main
  {f : ℤ → Prop}
-- given
  (h : ∃ i, f (-i)) :
-- imply
  ∃ i, f i :=
-- proof
  given h


-- created on 2019-02-13
-- updated on 2026-12-14
