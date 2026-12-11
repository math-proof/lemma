import Def.Nat.Matrix_FinAdd
import Lemma.Fin.EqOfSplitToSplit
import Lemma.Matrix.Interleave.eq.KroneckerDelta_ToSplit
import Lemma.Nat.Delta.eq.Ite
open Fin Matrix Nat


/-- The interleave matrix has orthonormal columns: `Pᵀ * P = 1`. -/
@[path]
private lemma main
  [Semiring α]
  {d : ℕ} :
-- imply
  (d.interleave (α := α))ᵀ * d.interleave (α := α) = 1 := by
-- proof
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.toSplit i)]
  ·
    rw [Interleave.eq.KroneckerDelta_ToSplit, Interleave.eq.KroneckerDelta_ToSplit,
      Delta.eq.Ite, Delta.eq.Ite]
    if h : i = j then
      simp [h]
    else
      have hne : (Fin.toSplit i : ℕ) ≠ Fin.toSplit j := by
        intro hval
        apply h
        simpa [Fin.EqOfSplitToSplit] using congrArg Fin.ofSplit (Fin.ext hval)
      simp [h, hne]
  ·
    intro k _ hk
    rw [Interleave.eq.KroneckerDelta_ToSplit]
    have hne : (k : ℕ) ≠ (Fin.toSplit i : ℕ) := fun hval => hk (Fin.ext hval)
    rw [Delta.eq.Ite]
    simp [hne]
  ·
    intro h
    exact absurd (Finset.mem_univ _) h


-- created on 2026-11-28
-- updated on 2026-12-11
