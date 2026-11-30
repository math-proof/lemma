import Instance.Data.Vector.Vector
import Lemma.Vector.GetDiv.eq.DivGet
import Lemma.Vector.EqGetReplicate
open Vector


@[path]
private lemma main
  [Div α]
  {n : ℕ}
-- given
  (v : List.Vector α n)
  (d : α) :
-- imply
  v / d = v / List.Vector.replicate n d := by
-- proof
  ext i
  rw [GetDiv.eq.DivGet.fin]
  rw [GetDiv.eq.DivGetS.fin]
  rw [EqGetReplicate]

@[path]
private lemma Fun
  [Div α]
  {n : ℕ}
-- given
  (v : Fin n → α)
  (d : α) :
-- imply
  v / d = v / Function.replicate n d := by
-- proof
  ext i
  rfl


-- created on 2025-10-11
-- updated on 2026-11-29
