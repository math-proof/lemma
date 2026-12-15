import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {A B : Set α} {x : α} [Decidable (x ∈ A)] [Decidable (x ∈ B)]
  {f g k : α → β}
  {p : β}
-- given
  (h : (if x ∈ A then f x else if x ∈ B then g x else k x) = p) :
-- imply
  (f x = p ∧ x ∈ A) ∨ (p = g x ∧ x ∈ B \ A) ∨ (p = k x ∧ x ∉ A ∪ B) := by
-- proof
  if hA : x ∈ A then
    simp only [ite_eq_left hA] at h
    exact Or.inl ⟨h, hA⟩
  else
    simp only [ite_eq_right hA] at h
    if hB : x ∈ B then
      simp only [ite_eq_left hB] at h
      exact Or.inr (Or.inl ⟨h.symm, hB, hA⟩)
    else
      simp only [ite_eq_right hB] at h
      exact Or.inr (Or.inr ⟨h.symm, fun hAB => hAB.elim hA hB⟩)

@[path]
private lemma given
  {A B : Set α} {x : α} [Decidable (x ∈ A)] [Decidable (x ∈ B)]
  {f g k : α → β}
  {p : β}
-- given
  (h : (if x ∈ A then f x else if x ∈ B then g x else k x) = p) :
-- imply
  (f x = p ∧ x ∈ A) ∨ (p = g x ∧ x ∈ B \ A) ∨ (p = k x ∧ x ∉ A ∪ B) := by
-- proof
  if hA : x ∈ A then
    simp only [ite_eq_left hA] at h
    exact Or.inl ⟨h, hA⟩
  else
    simp only [ite_eq_right hA] at h
    if hB : x ∈ B then
      simp only [ite_eq_left hB] at h
      exact Or.inr (Or.inl ⟨h.symm, hB, hA⟩)
    else
      simp only [ite_eq_right hB] at h
      exact Or.inr (Or.inr ⟨h.symm, fun hAB => hAB.elim hA hB⟩)


-- created on 2023-04-30
-- updated on 2026-12-15
