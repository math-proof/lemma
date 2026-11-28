import Def.LinearAlgebra.Matrix.Interleave
import Lemma.Fin.OfSplit.eq.Ite_Mul2
import Lemma.Nat.Delta.eq.Ite
import Lemma.Nat.Delta_OfSplit.eq.Delta_ToSplit
open Fin Matrix Nat


private lemma interleave_eq
  {d : ℕ}
-- given
  (k j : Fin (d + d)) :
-- imply
  Matrix.interleave d k j = (KroneckerDelta (k : ℕ) (j.toSplit : ℕ) : ℝ) := by
-- proof
  have hof :
    Matrix.interleave d k j = (KroneckerDelta (j : ℕ) (k.ofSplit : ℕ) : ℝ) := by
    simp only [Matrix.interleave, Matrix.of_apply, OfSplit.eq.Ite_Mul2]
    split_ifs <;> rfl
  rw [hof]
  exact congrArg (fun n : ℕ => (n : ℝ)) (Delta_OfSplit.eq.Delta_ToSplit k j)

/-- The interleave matrix has orthonormal rows: `P * Pᵀ = 1`. -/
@[path]
private lemma main
  {d : ℕ} :
-- imply
  Matrix.interleave d * (Matrix.interleave d)ᵀ = 1 := by
-- proof
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.ofSplit i)]
  ·
    rw [interleave_eq, interleave_eq, Delta.eq.Ite, Delta.eq.Ite]
    rw [Fin.EqToSplitOfSplit]
    if h : i = j then
      simp [h]
    else
      have hne : ((i : ℕ) ≠ (j : ℕ)) := fun hh => h (Fin.ext hh)
      have hne' : ¬ ((j : ℕ) = (i : ℕ)) := fun hh => hne hh.symm
      simp [h, hne']
  ·
    intro k _ hk
    rw [interleave_eq]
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
