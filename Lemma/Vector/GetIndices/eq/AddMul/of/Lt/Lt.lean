import Lemma.Vector.GetIndices.eq.AddMul
open Vector List


@[path]
private lemma main
  {m n : ℕ}
-- given
  (h_i : i < m)
  (h_j : j < n) :
-- imply
  (List.Vector.indices ⟨j, m * n, n⟩ (m * n))[i]'(by simpa [EqLengthSlice_Mul.of.Lt h_j]) = i * n + j :=
-- proof
  GetIndices.eq.AddMul ⟨i, h_i⟩ ⟨j, h_j⟩

@[path]
private lemma Fun
  {m n : ℕ}
-- given
  (h_i : i < m)
  (h_j : j < n) :
-- imply
  (Slice.indices ⟨j, m * n, n⟩ (m * n))[i]'(by simpa [EqLengthSlice_Mul.of.Lt h_j]) = i * n + j :=
-- proof
  GetIndices.eq.AddMul.fun ⟨i, h_i⟩ ⟨j, h_j⟩


-- created on 2025-11-10
-- updated on 2026-12-03
