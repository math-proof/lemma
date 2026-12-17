import Lemma.Bool.SEq.is.SEqCast.of.Eq
open Bool


@[path]
private lemma main
  {V : α → Sort v}
  {a : V n_a}
  {b : V n_b}
-- given
  (h₀ : n_a = n_a')
  (h₁ : n_b = n_b')
  (h₂ : a ≃ b) :
-- imply
  cast (congrArg V h₀) a ≃ cast (congrArg V h₁) b := by
-- proof
  apply SEqCast.of.SEq.Eq h₀
  apply SEq_Cast.of.SEq.Eq h₁ h₂


-- created on 2025-06-29
-- updated on 2026-12-15
