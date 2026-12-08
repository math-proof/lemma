import Lemma.Vector.GetUnflatten.eq.Get_AddMul
import Lemma.Vector.Div.eq.Div_Replicate
open Vector


@[path]
private lemma main
  [Div α]
  {m n : ℕ}
-- given
  (v : List.Vector α (m * n))
  (d : α) :
-- imply
  (v / d).unflatten = v.unflatten / List.Vector.replicate n d := by
-- proof
  ext i j
  rw [GetUnflatten.eq.Get_AddMul.fin]
  rw [Div.eq.Div_Replicate]
  rw [GetDiv.eq.DivGet.fin]
  repeat rw [GetDiv.eq.DivGetS.fin]
  rw [EqGetReplicate]
  simp [GetUnflatten.eq.Get_AddMul.fin]

@[path]
private lemma Fun
  [Div α]
  {m n : ℕ}
-- given
  (v : Fin (m * n) → α)
  (d : α) :
-- imply
  (v / d).unflatten = v.unflatten / Function.replicate n d := by
-- proof
  funext i j
  rfl


-- created on 2025-09-22
-- updated on 2026-12-08
