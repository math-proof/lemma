import Initialize.Tactic.Attr.Basic


/--
[CerednikDrinfeld_apply_apply_sub_apply_add_smul_eq_zero_of_reduction](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_CerednikDrinfeld_apply_apply_sub_apply_add_smul_eq_zero_of_reduction.lean)
-/
@[path]
private lemma main
  {J P : Type*} [AddCommGroup J] [AddCommGroup P]
  {D : AddSubgroup J}
  {g T : J → J}
  {h₀ : J → P}
  {F V : P →+ P}
  {ℓ : ℕ}
-- given
  (h₁ : ∀ t ∈ D, g t ∈ D)
  (h₂ : ∀ t ∈ D, T t ∈ D)
  (h₃ : ∀ x ∈ D, ∀ y ∈ D, h₀ (x + y) = h₀ x + h₀ y)
  (h₄ : ∀ x ∈ D, h₀ x = 0 → x = 0)
  (h₅ : ∀ t ∈ D, h₀ (g t) = F (h₀ t))
  (h₆ : ∀ t ∈ D, h₀ (T t) = F (h₀ t) + V (h₀ t))
  (h₇ : ∀ t ∈ D, V (F (h₀ t)) = ℓ • h₀ t) :
-- imply
  ∀ t ∈ D, g (g t) - T (g t) + ℓ • t = 0 := by
-- proof
  intro t ht
  have hgt := h₁ t ht
  have hneg : ∀ x ∈ D, h₀ (-x) = -h₀ x := by
    intro x hx
    have h0 : h₀ 0 = 0 := by
      have := h₃ 0 D.zero_mem 0 D.zero_mem
      rwa [add_zero, left_eq_add] at this
    have := h₃ x hx (-x) (D.neg_mem hx)
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have hsmul : ∀ (n : ℕ) (x : J), x ∈ D → h₀ (n • x) = n • h₀ x := by
    intro n x hx
    induction n with
    | zero =>
      have := h₃ 0 D.zero_mem 0 D.zero_mem
      rw [add_zero, left_eq_add] at this
      simpa using this
    | succ n ih => rw [succ_nsmul, succ_nsmul, h₃ _ (D.nsmul_mem hx n) _ hx, ih]
  apply h₄ _ (D.add_mem (D.sub_mem (h₁ _ hgt) (h₂ _ hgt)) (D.nsmul_mem ht ℓ))
  rw [h₃ _ (D.sub_mem (h₁ _ hgt) (h₂ _ hgt)) _ (D.nsmul_mem ht ℓ), sub_eq_add_neg,
    h₃ _ (h₁ _ hgt) _ (D.neg_mem (h₂ _ hgt)), hneg _ (h₂ _ hgt), hsmul ℓ t ht,
    h₅ _ hgt, h₆ _ hgt, h₅ _ ht, ← h₇ t ht]
  abel


-- created on 2026-10-05
-- updated on 2026-12-31
