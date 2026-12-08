import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Vector


@[path]
private lemma main
  [Div α]
  {s : List ℕ}
-- given
  (a b : List.Vector α s.prod) :
-- imply
  (a / b).splitAt d = a.splitAt d / b.splitAt d := by
-- proof
  ext i j
  repeat rw [GetDiv.eq.DivGetS.fin]
  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  rw [GetDiv.eq.DivGetS.fin]

@[path]
private lemma Fun
  [Div α]
  {s : List ℕ}
-- given
  (a b : Fin s.prod → α) :
-- imply
  (a / b).splitAt d = a.splitAt d / b.splitAt d := by
-- proof
  funext i j
  rfl


-- created on 2025-10-08
-- updated on 2026-12-08
