import Initialize.Tactic.Attr.Basic


@[path]
private lemma unshift
  {a b : ℤ}
  {g : ℤ → Prop}
-- given
  (h₀ : g (a - 1))
  (h₁ : ∀ k, a ≤ k → k < b → g k) :
-- imply
  ∀ k, a - 1 ≤ k → k < b → g k := by
-- proof
  intro k hk₀ hk₁
  obtain h | h := eq_or_lt_of_le hk₀
  ·
    simpa only [← h] using h₀
  ·
    exact h₁ k (by omega) hk₁

@[path]
private lemma push
  {a b : ℤ}
  {g : ℤ → Prop}
-- given
  (h₀ : g b)
  (h₁ : ∀ k, a ≤ k → k < b → g k) :
-- imply
  ∀ k, a ≤ k → k < b + 1 → g k := by
-- proof
  intro k hk₀ hk₁
  obtain h | h := lt_or_eq_of_le (Int.lt_add_one_iff.mp hk₁)
  ·
    exact h₁ k hk₀ h
  ·
    simpa only [h] using h₀


-- created on 2019-03-12
-- updated on 2026-12-13
