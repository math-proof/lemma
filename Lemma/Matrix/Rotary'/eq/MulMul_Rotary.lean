import Mathlib.Data.Nat.Cast.Defs
import Def.Nat.Matrix_FinAdd
import Def.FunctionFin_Real.Matrix_Fin_Real
import Syntax.LinearAlgebra.Matrix.Pow
import Lemma.Fin.OfSplit.eq.Ite_Mul2
import Lemma.Nat.Delta.eq.Ite
import Lemma.Nat.Delta_OfSplit.eq.Delta_ToSplit
open Fin Matrix Nat


private lemma toSplit_eq_castAdd_iff
  {d : ℕ}
-- given
  (i : Fin (d + d))
  (t : Fin d) :
-- imply
  (i = stepEven t) ↔ (i.toSplit = castAdd d t) := by
-- proof
  constructor
  ·
    intro h
    subst h
    apply Fin.ext
    simp [Fin.toSplit, stepEven, Fin.castAdd]
  ·
    intro h
    apply Fin.ext
    have hv : (i : ℕ) / 2 + (i : ℕ) % 2 * d = (t : ℕ) := by
      simpa [Fin.toSplit, Fin.castAdd] using congrArg Fin.val h
    have hdm := Nat.div_add_mod (i : ℕ) 2
    obtain h2 | h2 := Nat.mod_two_eq_zero_or_one (i : ℕ)
    ·
      simp only [h2, Nat.zero_mul, Nat.add_zero] at hv
      show (i : ℕ) = 2 * (t : ℕ)
      omega
    ·
      simp only [h2, Nat.one_mul] at hv
      show (i : ℕ) = 2 * (t : ℕ)
      omega

private lemma toSplit_eq_natAdd_iff
  {d : ℕ}
-- given
  (i : Fin (d + d))
  (t : Fin d) :
-- imply
  (i = stepOdd t) ↔ (i.toSplit = natAdd d t) := by
-- proof
  constructor
  ·
    intro h
    subst h
    apply Fin.ext
    simp [Fin.toSplit, stepOdd, Fin.natAdd]
    omega
  ·
    intro h
    apply Fin.ext
    have hv : (i : ℕ) / 2 + (i : ℕ) % 2 * d = d + (t : ℕ) := by
      simpa [Fin.toSplit, Fin.natAdd] using congrArg Fin.val h
    have hdm := Nat.div_add_mod (i : ℕ) 2
    obtain h2 | h2 := Nat.mod_two_eq_zero_or_one (i : ℕ)
    ·
      simp only [h2, Nat.zero_mul, Nat.add_zero] at hv
      show (i : ℕ) = 2 * (t : ℕ) + 1
      omega
    ·
      simp only [h2, Nat.one_mul] at hv
      show (i : ℕ) = 2 * (t : ℕ) + 1
      omega

private lemma interleave_eq
  {d : ℕ}
-- given
  (k j : Fin (d + d)) :
-- imply
  d.interleave (α := ℝ) k j = (KroneckerDelta (k : ℕ) (j.toSplit : ℕ) : ℝ) := by
-- proof
  have hof :
    d.interleave (α := ℝ) k j = (KroneckerDelta (j : ℕ) (k.ofSplit : ℕ) : ℝ) := by
    simp only [Nat.interleave, Matrix.of_apply, OfSplit.eq.Ite_Mul2]
    split_ifs <;> rfl
  rw [hof]
  exact congrArg (fun n : ℕ => (n : ℝ)) (Delta_OfSplit.eq.Delta_ToSplit k j)

private lemma transpose_mul_interleave
  {d : ℕ}
-- given
  (R : ℝ ^ [(d + d), (d + d)]) :
-- imply
  (d.interleave (α := ℝ))ᵀ * R = R.submatrix Fin.toSplit id := by
-- proof
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (Fin.toSplit i)]
  ·
    rw [interleave_eq, Delta.eq.Ite]
    simp
  ·
    intro k _ hk
    rw [interleave_eq, Delta.eq.Ite]
    have hne : (k : ℕ) ≠ (Fin.toSplit i : ℕ) := fun h => hk (Fin.ext h)
    simp [hne]
  ·
    intro h
    exact absurd (Finset.mem_univ _) h

private lemma submatrix_mul_interleave
  {d : ℕ}
-- given
  (R : ℝ ^ [(d + d), (d + d)]) :
-- imply
  R.submatrix Fin.toSplit id * d.interleave (α := ℝ) =
    R.submatrix Fin.toSplit Fin.toSplit := by
-- proof
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]
  rw [Finset.sum_eq_single (Fin.toSplit j)]
  ·
    rw [interleave_eq, Delta.eq.Ite]
    simp
  ·
    intro l _ hl
    rw [interleave_eq, Delta.eq.Ite]
    have hne : (l : ℕ) ≠ (Fin.toSplit j : ℕ) := fun h => hl (Fin.ext h)
    simp [hne]
  ·
    intro h
    exact absurd (Finset.mem_univ _) h

private lemma rotary_eq_submatrix
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  θ.rotary' = (θ.rotary).submatrix Fin.toSplit Fin.toSplit := by
-- proof
  ext i j
  simp only [Function.rotary', Function.rotary, Function.rotaryOn, Matrix.of_apply,
    Matrix.submatrix_apply, toSplit_eq_castAdd_iff, toSplit_eq_natAdd_iff]

/-- The interleaved rotary matrix is the half-split rotary matrix conjugated by the
interleave permutation: \(R'(\theta) = P^{\top} R(\theta) P\). -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  θ.rotary' =
    (d.interleave (α := ℝ))ᵀ * θ.rotary * d.interleave (α := ℝ) := by
-- proof
  rw [transpose_mul_interleave, submatrix_mul_interleave]
  exact rotary_eq_submatrix θ


-- created on 2026-11-28
-- updated on 2026-12-11
