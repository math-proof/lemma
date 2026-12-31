module
public import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [Preorder α]
  {a b c : α}
-- given
  (h₀ : a > b)
  (h₁ : b > c) :
-- imply
  a > c :=
-- proof
  gt_trans h₀ h₁

@[path]
private lemma subst
  {y b x t k : ℝ}
-- given
  (hk : k > 0)
  (h₀ : y > x * k + b)
  (h₁ : x > t) :
-- imply
  y > t * k + b := by
-- proof
  have hmul : x * k > t * k := mul_lt_mul_of_pos_right h₁ hk
  linarith [h₀]


-- created on 2018-05-19
-- updated on 2026-12-06
