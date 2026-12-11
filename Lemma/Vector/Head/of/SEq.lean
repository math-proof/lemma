import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Lemma.Vector.Get.of.SEq.Lt
import Lemma.Vector.Head.eq.Get_0
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
  {a : List.Vector α (.succ n)}
  {b : List.Vector α (.succ n')}
-- given
  (h : a ≃ b) :
-- imply
  a.head = b.head := by
-- proof
  simp [Head.eq.Get_0]
  exact Get.of.SEq.Lt.fin (by simp) h

@[path]
private lemma Fun
  {a : Fin (.succ n) → α}
  {b : Fin (.succ n') → α}
-- given
  (h : a ＝ b) :
-- imply
  a.head = b.head := by
-- proof
  simp [Head.eq.Get_0.fun]
  apply Get.of.SEq.Lt.fun (i := 0)
  exact h


-- created on 2026-08-08
-- updated on 2026-12-04
