import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Lemma.Tensor.Length.of.Eq
open Tensor


@[path]
private lemma main
  {X : Tensor α s}
  {Y : Tensor α s'}
-- given
  (h : X ≃ Y) :
-- imply
  X.length = Y.length := by
-- proof
  apply Length.of.Eq h.left


@[path]
private lemma shape
  {X : Tensor α s}
  {Y : Tensor α s'}
-- given
  (h : X ≃ Y) :
-- imply
  s.length = s'.length := by
-- proof
  rw [h.left]


-- created on 2025-06-24
-- updated on 2026-10-26
