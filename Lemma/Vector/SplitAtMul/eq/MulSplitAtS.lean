import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Vector


@[path]
private lemma main
  [Mul α]
  {s : List ℕ}
-- given
  (a b : List.Vector α s.prod)
  (d : ℕ) :
-- imply
  (a * b).splitAt d = a.splitAt d * b.splitAt d := by
-- proof
  ext q r
  simp [GetMul.eq.MulGetS.fin]
  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  simp [GetMul.eq.MulGetS.fin]

@[path]
private lemma Fun
  [Mul α]
  {s : List ℕ}
-- given
  (a b : Fin s.prod → α)
  (d : ℕ) :
-- imply
  (a * b).splitAt d = a.splitAt d * b.splitAt d := by
-- proof
  funext i j
  rfl


-- created on 2025-12-03
-- updated on 2026-12-08
