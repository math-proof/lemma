import Notation.Logic.SEq
import Theorem.SEq.SEq.SEq
import Theorem.SEq.SEq
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {V : α → Sort v}
  {a : V n₀}
  {b : V n₁}
  {c : V n₂}
-- given
  (h₀ : a ≃ c)
  (h₁ : b ≃ c) :
-- imply
  a ≃ b :=
-- proof
  h₀.trans h₁.symm


-- created on 2025-04-20
-- updated on 2026-12-15
