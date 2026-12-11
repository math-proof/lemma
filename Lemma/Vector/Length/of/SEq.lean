import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Instance.Data.Vector.Vector
import Instance.HEqual.FunctionFin.FunctionFin


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h : a ≃ b) :
-- imply
  a.length = b.length := by
-- proof
  simp [h.left]

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h : a ＝ b) :
-- imply
  a.length = b.length := by
-- proof
  simp [Function.length, h.left]


-- created on 2025-05-31
-- updated on 2026-12-02
