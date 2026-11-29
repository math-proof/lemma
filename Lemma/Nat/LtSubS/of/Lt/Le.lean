module
public import Initialize.Tactic.Attr.Basic
public section


@[path]
private lemma main
  {a b : ℕ}
-- given
  (h₀ : c ≤ a)
  (h₁ : a < b) :
-- imply
  a - c < b - c := by
-- proof
  apply Nat.sub_lt_sub_right h₀ h₁


-- created on 2025-06-19
-- updated on 2026-11-29
