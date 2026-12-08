import Lemma.Vector.GetExp.eq.ExpGet
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Vector Exp


@[path]
private lemma main
  [Exp α]
  {s : List ℕ}
-- given
  (x : List.Vector α s.prod)
  (d : ℕ) :
-- imply
  exp (x.splitAt d) = (exp x).splitAt d := by
-- proof
  ext i j
  repeat rw [GetExp.eq.ExpGet.fin]
  repeat rw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  rw [GetExp.eq.ExpGet.fin]

@[path]
private lemma Fun
  [Exp α]
  {s : List ℕ}
-- given
  (x : Fin s.prod → α)
  (d : ℕ) :
-- imply
  exp (x.splitAt d) = (exp x).splitAt d := by
-- proof
  funext i j
  rfl


-- created on 2025-11-29
-- updated on 2026-12-08
