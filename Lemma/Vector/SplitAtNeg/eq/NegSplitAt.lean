import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Vector


@[path]
private lemma main
  [Neg α]
  {s : List ℕ}
-- given
  (x : List.Vector α s.prod) :
-- imply
  (-x).splitAt d = -x.splitAt d := by
-- proof
  ext i j
  simp [GetNeg.eq.NegGet.fin]
  simp [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  rw [GetNeg.eq.NegGet.fin]

@[path]
private lemma Fun
  [Neg α]
  {s : List ℕ}
-- given
  (x : Fin s.prod → α) :
-- imply
  (-x).splitAt d = -x.splitAt d := by
-- proof
  funext i j
  rfl


-- created on 2025-12-04
-- updated on 2026-12-08
