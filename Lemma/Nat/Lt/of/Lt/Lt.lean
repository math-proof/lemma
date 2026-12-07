module
public import Initialize.Tactic.Attr.Basic


/--
This lemma establishes the transitivity of the less-than relation in a preorder.
Given elements `a < b` and `b < c`, it concludes `a < c` by applying the transitivity property of the preorder's ordering relation.
-/
@[path]
private lemma main
  [Preorder α]
  {a b c : α}
-- given
  (h₀ : a < b)
  (h₁ : b < c) :
-- imply
  a < c :=
-- proof
  lt_trans h₀ h₁

@[path]
private lemma subst
  {y b x t k : ℝ}
-- given
  (hk : k > 0)
  (h₀ : y < x * k + b)
  (h₁ : x < t) :
-- imply
  y < t * k + b := by
-- proof
  have h := mul_lt_mul_of_pos_right h₁ hk
  linarith [h₀]


-- created on 2018-10-11
-- updated on 2026-12-07
