import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {Vector : α → Sort v}
  {a : Vector n₀}
  {b : Vector n₁}
  {c : Vector n₂}
-- given
  (h₀ : a ≃ c)
  (h₁ : b ≃ c) :
-- imply
  a ≃ b :=
-- proof
  h₀.trans h₁.symm


-- created on 2025-04-20
-- updated on 2026-10-26
