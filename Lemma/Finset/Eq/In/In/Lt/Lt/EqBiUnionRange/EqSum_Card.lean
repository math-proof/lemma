import Initialize.Tactic.Attr.Basic


/-- If finsets `w i` (`i < k`) have total size `|⋃ w i|`, they are pairwise disjoint. -/
@[path]
private lemma main
  {w : ℕ → Finset ℕ}
  {k M j i₁ i₂ : ℕ}
-- given
  (h₀ : ∑ i < k, (w i).card = M)
  (h₁ : (Finset.range k).biUnion w = Finset.range M)
  (h_i₁ : i₁ < k)
  (h_i₂ : i₂ < k)
  (h_j₁ : j ∈ w i₁)
  (h_j₂ : j ∈ w i₂) :
-- imply
  i₁ = i₂ := by
-- proof
  by_contra hne
  have m1 : i₁ ∈ Finset.range k := Finset.mem_range.mpr h_i₁
  have m2 : i₂ ∈ (Finset.range k).erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_range.mpr h_i₂⟩
  set rest := ((Finset.range k).erase i₁).erase i₂
  have hsum : M = (w i₁).card + ((w i₂).card + ∑ i ∈ rest, (w i).card) := by
    rw [← h₀]
    try simp only [Nat.Iio_eq_range] at *
    rw [← Finset.add_sum_erase _ _ m1, ← Finset.add_sum_erase _ _ m2]
  have hsub : (Finset.range k).biUnion w ⊆ (w i₁ ∪ w i₂) ∪ rest.biUnion w := by
    intro y hy
    simp only [Finset.mem_biUnion, Finset.mem_union, rest, Finset.mem_erase] at hy ⊢
    obtain ⟨i, hi, hy⟩ := hy
    if e1 : i = i₁ then
      subst e1
      exact Or.inl (Or.inl hy)
    else if e2 : i = i₂ then
      subst e2
      exact Or.inl (Or.inr hy)
    else
      exact Or.inr ⟨i, ⟨e2, e1, hi⟩, hy⟩
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le (w i₁ ∪ w i₂) (rest.biUnion w)
  have h3 := Finset.card_biUnion_le (s := rest) (t := w)
  have h4 := Finset.card_union_add_card_inter (w i₁) (w i₂)
  have h5 : 0 < (w i₁ ∩ w i₂).card := Finset.card_pos.mpr ⟨j, Finset.mem_inter.mpr ⟨h_j₁, h_j₂⟩⟩
  rw [h₁, Finset.card_range] at h1
  omega


-- created on 2026-10-07
