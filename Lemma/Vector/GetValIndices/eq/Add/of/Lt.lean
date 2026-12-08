import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Vector.GetIndices.eq.Add
open Vector


@[path]
private lemma nat
  {j n i : ℕ}
-- given
  (h : i < _) :
-- imply
  (List.Vector.indices ⟨j, (n + j : ℕ), 1⟩ (n + j)).val[i] = i + j := by
-- proof
  let slice : Slice := ⟨j, (n + j : ℕ), 1⟩
  have h_nj : slice.length (n + j) = (List.Vector.indices slice (n + j)).val.length := by
    simp
  rw [← h_nj] at h
  let i : Fin _ := ⟨i, h⟩
  have := GetIndices.eq.Add j n i
  assumption

@[path]
private lemma main
  {j n i : ℕ}
-- given
  (h : i < _) :
-- imply
  (List.Vector.indices ⟨j, n + j, 1⟩ (n + j)).val[i] = i + j := by
-- proof
  let slice : Slice := ⟨j, (n + j : ℕ), 1⟩
  have h_nj : slice.length (n + j) = (List.Vector.indices slice (n + j)).val.length := by
    simp
  apply nat h

@[path]
private lemma Fun_nat
  {j n i : ℕ}
-- given
  (h : i < _) :
-- imply
  (Slice.indices ⟨j, (n + j : ℕ), 1⟩ (n + j))[i] = i + j := by
-- proof
  unfold Slice.indices
  rw [GetElem.fin_apply]
  exact GetIndices.eq.Add j n ⟨i, h⟩

@[path]
private lemma Fun
  {j n i : ℕ}
-- given
  (h : i < _) :
-- imply
  (Slice.indices ⟨j, n + j, 1⟩ (n + j))[i] = i + j := by
-- proof
  apply Fun_nat h


-- created on 2025-05-28
-- updated on 2026-11-30
