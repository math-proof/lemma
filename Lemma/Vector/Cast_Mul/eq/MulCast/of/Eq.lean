import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetMul.eq.MulGet
open Vector


@[path]
private lemma main
  [Mul α]
-- given
  (h : n = n')
  (x : List.Vector α n)
  (a : α) :
-- imply
  have h := congrArg (List.Vector α) h
  cast h (x * a) = cast h x * a := by
-- proof
  ext i
  rw [GetMul.eq.MulGet.fin]
  simp [GetCast.eq.Get.of.Eq.fin h]
  rw [GetMul.eq.MulGet.fin]

@[path]
private lemma Fun
  [Mul α]
-- given
  (h : n = n')
  (x : Fin n → α)
  (a : α) :
-- imply
  have h := congrArg (fun k => Fin k → α) h
  cast h (x * a) = cast h x * a := by
-- proof
  subst h
  rfl


-- created on 2025-12-01
-- updated on 2026-11-29
