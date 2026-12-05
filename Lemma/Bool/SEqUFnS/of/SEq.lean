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
  {Vector : N → Sort v}
  {a : Vector n}
  {b : Vector n'}
  {g : N → N}
-- given
  (h : a ≃ b)
  (f : {n : N} → Vector n → Vector (g n)) :
-- imply
  f a ≃ f b := by
-- proof
  let ⟨h_s, h⟩ := h
  constructor
  repeat congr


-- created on 2025-07-13
