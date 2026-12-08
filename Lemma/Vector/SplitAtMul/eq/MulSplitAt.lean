import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Vector


@[path]
private lemma main
  [Mul α]
  {s : List ℕ}
-- given
  (x : List.Vector α s.prod)
  (a : α)
  (d : ℕ) :
-- imply
  (x * a).splitAt d = x.splitAt d * List.Vector.replicate (s.drop d).prod a := by
-- proof
  ext q r
  simp [GetMul.eq.MulGet.fin]
  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  simp [GetMul.eq.MulGet.fin]
  simp [GetMul.eq.MulGetS.fin]
  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]

@[path]
private lemma Fun
  [Mul α]
  {s : List ℕ}
-- given
  (x : Fin s.prod → α)
  (a : α)
  (d : ℕ) :
-- imply
  (x * a).splitAt d = x.splitAt d * Function.replicate (s.drop d).prod a := by
-- proof
  funext i j
  rfl


-- created on 2025-12-01
-- updated on 2026-12-08
