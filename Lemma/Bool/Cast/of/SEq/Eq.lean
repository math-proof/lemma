import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Initialize.Tactic.Attr.Basic


@[path]
private lemma left
  {Vector : α → Sort v}
  {a : Vector n_a}
  {b : Vector n_b}
-- given
  (h₀ : n_a = n)
  (h₁ : a ≃ b) :
-- imply
  have h_a := congrArg Vector h₀
  have h_b : Vector n_b = Vector n := by rwa [← h₁.left]
  cast h_a a = cast h_b b := by
-- proof
  let ⟨h_n, h₁⟩ := h₁
  subst h_n
  have h₁ := HEq.eq h₁
  simp_all


@[path]
private lemma main
  {Vector : α → Sort v}
  {a : Vector n_a}
  {b : Vector n_b}
-- given
  (h₀ : n_b = n)
  (h₁ : a ≃ b) :
-- imply
  have h_a : Vector n_a = Vector n := by rw [h₁.left, h₀]
  cast h_a a = cast (congrArg Vector h₀) b := by
-- proof
  apply left _ h₁
  rw [h₁.left, h₀]


-- created on 2025-05-30
-- updated on 2026-10-26
