import Initialize.Tactic.Attr.Basic
open Bool Nat


@[path]
private lemma main
  {m n : ℕ}
  {p : ℕ → Prop}
-- given
  (h₀ : ∃ i < m, p i)
  (h₁ : m ≤ n) :
-- imply
  ∃ i < min m n, p i := by
-- proof
  simpa only [min_eq_left h₁] using h₀


-- created on 2022-01-08
-- updated on 2026-12-14
