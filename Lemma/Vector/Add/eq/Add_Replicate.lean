import Lemma.Vector.GetAdd.eq.AddGetS
import Lemma.Vector.GetAdd.eq.AddGet
open Vector


@[path]
private lemma main
  [Add α]
-- given
  (x : List.Vector α n)
  (a : α) :
-- imply
  x + a = x + List.Vector.replicate n a := by
-- proof
  ext i
  rw [GetAdd.eq.AddGet.fin]
  simp [GetAdd.eq.AddGetS.fin]

@[path]
private lemma Fun
  [Add α]
-- given
  (x : Fin n → α)
  (a : α) :
-- imply
  x + a = x + Function.replicate n a := by
-- proof
  ext i
  rfl


-- created on 2025-12-01
-- updated on 2026-11-29
