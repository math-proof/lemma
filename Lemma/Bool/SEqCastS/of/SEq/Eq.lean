import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Lemma.Bool.Cast.of.SEq.Eq
open Bool


@[path]
private lemma left
  {Vector : α → Sort v}
  {a : Vector n_a}
  {b : Vector n_b}
-- given
  (h_a : n_a = n)
  (h_eq : a ≃ b) :
-- imply
  cast (congrArg Vector h_a) a ≃ cast (congrArg Vector (show n_b = n by rwa [← h_eq.left])) b := by
-- proof
  have := Cast.of.SEq.Eq.left h_a h_eq
  aesop


@[path]
private lemma main
  {Vector : α → Sort v}
  {a : Vector n_a}
  {b : Vector n_b}
-- given
  (h_b : n_b = n)
  (h_eq : a ≃ b) :
-- imply
  cast (congrArg Vector (show n_a = n by rwa [h_eq.left])) a ≃ cast (congrArg Vector h_b) b := by
-- proof
  have := Cast.of.SEq.Eq h_b h_eq
  aesop


-- created on 2025-10-06
