import Def.Nat.Matrix_FinAdd
import Lemma.Fin.EqOfSplitToSplit
import Lemma.Fin.EqToSplitOfSplit
import Lemma.Matrix.Interleave.eq.KroneckerDelta_ToSplit
import Lemma.Nat.Delta.eq.Ite
open Fin Matrix Nat


/-- The interleave matrix has orthonormal rows: `P * Pᵀ = 1`. -/
@[path]
private lemma main
  [Semiring α]
  {d : ℕ} :
-- imply
  d.interleave (α := α) * (d.interleave (α := α))ᵀ = 1 := by
-- proof
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.ofSplit i)]
  ·
    rw [Interleave.eq.KroneckerDelta_ToSplit, Interleave.eq.KroneckerDelta_ToSplit,
      Delta.eq.Ite, Delta.eq.Ite]
    rw [Fin.EqToSplitOfSplit]
    if h : i = j then
      simp [h]
    else
      have hne : ((i : ℕ) ≠ (j : ℕ)) := fun hh => h (Fin.ext hh)
      have hne' : ¬ ((j : ℕ) = (i : ℕ)) := fun hh => hne hh.symm
      simp [h, hne']
  ·
    intro k _ hk
    rw [Interleave.eq.KroneckerDelta_ToSplit]
    have hne : (i : ℕ) ≠ (Fin.toSplit k : ℕ) := by
      intro h
      apply hk
      have := congrArg Fin.ofSplit (Fin.ext h)
      simpa [Fin.EqOfSplitToSplit, eq_comm] using this
    rw [Delta.eq.Ite]
    simp [hne]
  ·
    intro h
    exact absurd (Finset.mem_univ _) h


-- created on 2026-11-28
-- updated on 2026-12-11
