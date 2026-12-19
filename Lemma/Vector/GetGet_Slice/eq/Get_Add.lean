import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
open List Vector


@[path]
private lemma main
  {a b n : ℕ}
-- given
  (x : List.Vector α n)
  (j : Fin (Slice.length ⟨(a : ℤ), (b : ℤ), 1⟩ n)) :
-- imply
  x[a:b][j] = x[a + (j : ℕ)]'(by have hj := j.isLt; simp only [LengthSlice.eq.SubMin] at hj; omega) := by
-- proof
  have hj := j.isLt
  simp only [LengthSlice.eq.SubMin] at hj
  exact GetGetSlice.eq.Get_Add.of.GtSubMin hj x

@[path]
private lemma Fun
  {a b n : ℕ}
-- given
  (x : Fin n → α)
  (j : Fin (Slice.length ⟨(a : ℤ), (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨(a : ℤ), (b : ℤ), 1⟩ j = x ⟨a + j.val, by have hj := j.isLt; simp only [LengthSlice.eq.SubMin] at hj; omega⟩ := by
-- proof
  have hj := j.isLt
  simp only [LengthSlice.eq.SubMin] at hj
  exact Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun hj x


-- created on 2026-12-18
