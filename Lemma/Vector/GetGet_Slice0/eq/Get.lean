import Lemma.Vector.GetGet_Slice.eq.Get_Add
open List Vector


@[path]
private lemma main
  {b n : ℕ}
-- given
  (x : List.Vector α n)
  (j : Fin (Slice.length ⟨0, (b : ℤ), 1⟩ n)) :
-- imply
  x[0:b][j] = x[(j : ℕ)]'(by have hj := j.isLt; change j.val < Slice.length ⟨((0 : ℕ) : ℤ), (b : ℤ), 1⟩ n at hj; simp only [LengthSlice.eq.SubMin] at hj; omega) := by
-- proof
  have h := GetGet_Slice.eq.Get_Add (a := 0) (b := b) x j
  simp only [Nat.zero_add] at h
  exact h

@[path]
private lemma Fun
  {b n : ℕ}
-- given
  (x : Fin n → α)
  (j : Fin (Slice.length ⟨0, (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨0, (b : ℤ), 1⟩ j = x ⟨j.val, by have hj := j.isLt; change j.val < Slice.length ⟨((0 : ℕ) : ℤ), (b : ℤ), 1⟩ n at hj; simp only [LengthSlice.eq.SubMin] at hj; omega⟩ := by
-- proof
  have h := Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := b) x j
  simp only [Nat.zero_add] at h
  exact h


-- created on 2026-12-21
