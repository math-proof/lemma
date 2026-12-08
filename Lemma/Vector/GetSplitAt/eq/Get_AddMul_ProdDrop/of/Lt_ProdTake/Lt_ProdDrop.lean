import Lemma.Vector.GetSplitAt.eq.Get_AddMul_ProdDrop
open Vector List


/--
attribute generated:
- [path](?lemma=Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop)
- [fin](?lemma=Vector.GetSplitAt.eq.Get_AddMul_ProdDrop.of.Lt_ProdTake.Lt_ProdDrop.fin)
-/
@[path, fin]
private lemma main
  {s : List ℕ}
  {d : ℕ}
-- given
  (h_i : i < (s.take d).prod)
  (h_j : j < (s.drop d).prod)
  (v : List.Vector α s.prod) :
-- imply
  have : i * (s.drop d).prod + j < s.prod := by
    rw [Prod.eq.MulProdS s d]
    apply Nat.AddMul.lt.Mul ⟨i, h_i⟩ ⟨j, h_j⟩
  (v.splitAt d)[i, j] = v[i * (s.drop d).prod + j] := by
-- proof
  let i' : Fin (s.take d).prod := ⟨i, h_i⟩
  let j' : Fin (s.drop d).prod := ⟨j, h_j⟩
  have h_i' : i' = i := rfl
  have h_j' : j' = j := rfl
  simp [← h_i', ← h_j']
  apply GetSplitAt.eq.Get_AddMul_ProdDrop

@[path, Fun]
private lemma Fun
  {s : List ℕ}
  {d : ℕ}
-- given
  (h_i : i < (s.take d).prod)
  (h_j : j < (s.drop d).prod)
  (v : Fin s.prod → α) :
-- imply
  have : i * (s.drop d).prod + j < s.prod := by
    rw [Prod.eq.MulProdS s d]
    apply Nat.AddMul.lt.Mul ⟨i, h_i⟩ ⟨j, h_j⟩
  (v.splitAt d)[i][j] = v[i * (s.drop d).prod + j] := by
-- proof
  let i' : Fin (s.take d).prod := ⟨i, h_i⟩
  let j' : Fin (s.drop d).prod := ⟨j, h_j⟩
  have h_i' : i' = i := rfl
  have h_j' : j' = j := rfl
  simp [← h_i', ← h_j']
  unfold Function.splitAt
  apply congrArg v
  apply Fin.ext
  simp
  ring


-- created on 2025-07-08
-- updated on 2026-12-08
