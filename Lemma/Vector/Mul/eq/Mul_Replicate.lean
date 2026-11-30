import Lemma.Vector.GetMul.eq.MulGetS
import Lemma.Vector.GetMul.eq.MulGet
open Vector


@[path]
private lemma main
  [Mul α]
-- given
  (x : List.Vector α n)
  (a : α) :
-- imply
  x * a = x * List.Vector.replicate n a := by
-- proof
  ext i
  rw [GetMul.eq.MulGet.fin]
  simp [GetMul.eq.MulGetS.fin]

@[path]
private lemma Fun
  [Mul α]
-- given
  (x : Fin n → α)
  (a : α) :
-- imply
  x * a = x * Function.replicate n a :=
-- proof
  rfl


-- created on 2025-12-01
-- updated on 2026-11-30
