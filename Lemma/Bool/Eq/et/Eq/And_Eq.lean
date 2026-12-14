import Initialize.Tactic.Attr.Basic


@[path]
private lemma just_intonation
  {a b c : α}
-- given
  (h : a = b ∧ b = c) :
-- imply
  a = c ∧ b = c := by
-- proof
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans h₂, h₂⟩

@[path]
private lemma fst_and_trans_eq
  {a b c : α}
-- given
  (h : a = b ∧ b = c) :
-- imply
  a = b ∧ a = c :=
-- proof
  ⟨h.1, h.1.trans h.2⟩


-- created on 2021-11-24
-- updated on 2026-12-13
