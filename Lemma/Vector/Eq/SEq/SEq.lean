import Lemma.Bool.SEq.is.Eq
open Bool


@[path]
private lemma main
  {V : α → Sort v}
  {a c : V n}
  {b : V n'}
-- given
  (h₀ : a ≃ b)
  (h₁ : b ≃ c) :
-- imply
  a = c := by
-- proof
  apply Eq.of.SEq
  apply h₀.trans h₁


-- created on 2025-10-10
-- updated on 2026-12-14
