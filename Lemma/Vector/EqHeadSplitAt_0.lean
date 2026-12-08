import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
import Lemma.Vector.Head.eq.Get_0
open Vector


@[path]
private lemma main
  {s : List ℕ}
-- given
  (v : List.Vector α s.prod) :
-- imply
  (v.splitAt 0).head = v := by
-- proof
  erw [Head.eq.Get_0.fin]
  apply Eq.of.All_EqGetS.fin
  intros
  erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  aesop

@[path]
private lemma Fun
  {s : List ℕ}
-- given
  (v : Fin s.prod → α) :
-- imply
  (v.splitAt 0).head = v := by
-- proof
  have h_take : (s.take 0).prod = 1 := by simp
  let i0 : Fin (s.take 0).prod := ⟨0, by omega⟩
  funext i
  change (v.splitAt 0) i0 i = v[i]
  unfold Function.splitAt
  apply congrArg v
  apply Fin.ext
  simp only [i0, List.drop_zero, Nat.mul_zero, Nat.add_zero]


-- created on 2026-05-03
-- updated on 2026-12-08
