import Instance.Data.Vector.Vector
import Lemma.Bool.OrOr.is.Or_Or
import Lemma.List.EqLengthSlice
import Lemma.List.GetSlicedIndices.eq.Add.of.Lt.LeAddS.Lt_Add
open List Bool Int Nat


@[path]
private lemma main
-- given
  (j n : ℕ)
  (i : Fin _) :
-- imply
  (List.Vector.indices ⟨j, n + j, 1⟩ (n + j))[i] = (i : ℕ) + j := by
-- proof
  unfold List.Vector.indices
  unfold Slice.range
  simp
  have hi := i.isLt
  simp [EqLengthSlice] at hi
  split_ifs with h
  ·
    rw [AddCoeS.eq.CoeAdd] at h
    repeat rw [EqAdd_Mul_DivSub1Sign_2] at h
    simp at h
    rw [OrOr.is.Or_Or] at h
    obtain h | h | h := h <;> linarith
  ·
    simp [GetElem.getElem]
    simp [List.Vector.get]
    rw [← GetSlicedIndices.eq.Add.of.Lt.LeAddS.Lt_Add (show j < n + j by omega) (show n + j ≤ n + j by simp_all) (show i < n by simp_all)]
    congr
    .
      simp [EqAdd_Mul_DivSub1Sign_2]
    .
      rw [AddCoeS.eq.CoeAdd]
      rw [EqAdd_Mul_DivSub1Sign_2]
      simp only [EqToNat]
      simp

@[path]
private lemma coe
-- given
  (j n : ℕ)
  (i : Fin _) :
-- imply
  (List.Vector.indices ⟨j, (n + j : ℕ), 1⟩ (n + j))[i] = (i : ℕ) + j :=
-- proof
  main j n i

@[path]
private lemma Fun
-- given
  (j n : ℕ)
  (i : Fin _) :
-- imply
  (Slice.indices ⟨j, n + j, 1⟩ (n + j))[i] = (i : ℕ) + j := by
-- proof
  simpa [Slice.indices, GetElem.getElem] using main j n i

@[path]
private lemma Fun_coe
-- given
  (j n : ℕ)
  (i : Fin _) :
-- imply
  (Slice.indices ⟨j, (n + j : ℕ), 1⟩ (n + j))[i] = (i : ℕ) + j :=
-- proof
  Fun j n i


-- created on 2025-05-23
-- updated on 2026-11-30
