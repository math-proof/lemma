import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {a b : ℕ}
  {g f : ℕ → ℤ}
-- given
  (h : a ≤ b)
  (h₀ : g b = f b)
  (h₁ : ∏ k ∈ Finset.Ico a b, g k = ∏ k ∈ Finset.Ico a b, f k) :
-- imply
  ∏ k ∈ Finset.Ico a (b + 1), g k = ∏ k ∈ Finset.Ico a (b + 1), f k := by
-- proof
  rw [Finset.prod_Ico_succ_top h, Finset.prod_Ico_succ_top h, h₀, h₁]


-- created on 2026-12-28
