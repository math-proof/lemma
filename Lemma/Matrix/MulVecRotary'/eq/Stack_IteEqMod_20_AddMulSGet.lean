import Lemma.Fin.Sum.eq.AddSumS
import Lemma.Matrix.Rotary.eq.VstackHstackSSMulS_1
import Lemma.Matrix.Rotary'.eq.Rotary
import Mathlib
import Def.FunctionFin_Real.Matrix_Fin_Real
import Def.Fin.FinAdd
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
open Fin Matrix
open scoped Matrix
set_option maxHeartbeats 500000


private lemma toSplit_stepEven
  {d : ℕ}
-- given
  (a : Fin d) :
-- imply
  (a.stepEven).toSplit = a.castAdd d := by
-- proof
  apply Fin.ext
  simp [Fin.toSplit, Fin.stepEven, Fin.castAdd]

private lemma toSplit_stepOdd
  {d : ℕ}
-- given
  (a : Fin d) :
-- imply
  (a.stepOdd).toSplit = a.natAdd d := by
-- proof
  apply Fin.ext
  simp [Fin.toSplit, Fin.stepOdd, Fin.natAdd]
  omega

private lemma block_ee
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (a b : Fin d) :
-- imply
  θ.rotary' a.stepEven b.stepEven = if a = b then θ.cos a else 0 := by
-- proof
  rw [Rotary'.eq.Rotary, toSplit_stepEven, toSplit_stepEven, Rotary.eq.VstackHstackSSMulS_1]
  simp only [vstack, hstack, of_apply, vec_smul_apply, one_apply]
  by_cases h : a = b <;> simp [h]

private lemma block_eo
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (a b : Fin d) :
-- imply
  θ.rotary' a.stepEven b.stepOdd = if a = b then -θ.sin a else 0 := by
-- proof
  have hb : ¬ ((b.natAdd d : Fin (d + d)) : ℕ) < d := by
    simp only [Fin.val_natAdd]
    omega
  rw [Rotary'.eq.Rotary, toSplit_stepEven, toSplit_stepOdd, Rotary.eq.VstackHstackSSMulS_1]
  simp only [vstack, hstack, of_apply, dite_eq_right hb, vec_smul_apply, one_apply]
  by_cases h : a = b <;> simp [h]

private lemma block_oe
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (a b : Fin d) :
-- imply
  θ.rotary' a.stepOdd b.stepEven = if a = b then θ.sin a else 0 := by
-- proof
  have ha : ¬ ((a.natAdd d : Fin (d + d)) : ℕ) < d := by
    simp only [Fin.val_natAdd]
    omega
  rw [Rotary'.eq.Rotary, toSplit_stepOdd, toSplit_stepEven, Rotary.eq.VstackHstackSSMulS_1]
  simp only [vstack, hstack, of_apply, dite_eq_right ha, vec_smul_apply, one_apply]
  by_cases h : a = b <;> simp [h]

private lemma block_oo
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (a b : Fin d) :
-- imply
  θ.rotary' a.stepOdd b.stepOdd = if a = b then θ.cos a else 0 := by
-- proof
  have ha : ¬ ((a.natAdd d : Fin (d + d)) : ℕ) < d := by
    simp only [Fin.val_natAdd]
    omega
  have hb : ¬ ((b.natAdd d : Fin (d + d)) : ℕ) < d := by
    simp only [Fin.val_natAdd]
    omega
  rw [Rotary'.eq.Rotary, toSplit_stepOdd, toSplit_stepOdd, Rotary.eq.VstackHstackSSMulS_1]
  simp only [vstack, hstack, of_apply, dite_eq_right ha, dite_eq_right hb, vec_smul_apply,
    one_apply]
  by_cases h : a = b <;> simp [h]

/--
Interleaved rotation applied to a vector, entrywise: an even coordinate
`j = 2p` mixes with its right neighbour `j + 1`, and an odd coordinate mixes with
its left neighbour `j - 1`.
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (x : Fin (d + d) → ℝ) :
-- imply
  θ.rotary' *ᵥ x =
    [j < d + d]
      if hj : (j : ℕ) % 2 = 0 then
        x[j] * θ.cos ⟨(j : ℕ) / 2, by omega⟩ -
          x[(⟨(j : ℕ) + 1, by omega⟩ : Fin (d + d))] *
            θ.sin ⟨(j : ℕ) / 2, by omega⟩
      else
        x[j] * θ.cos ⟨(j : ℕ) / 2, by omega⟩ +
          x[(⟨(j : ℕ) - 1, by omega⟩ : Fin (d + d))] *
            θ.sin ⟨(j : ℕ) / 2, by omega⟩ := by
-- proof
  funext j
  simp only [mulVec, dotProduct]
  if hj : (j : ℕ) % 2 = 0 then
    rw [dite_eq_left hj]
    let t0 : Fin d := ⟨(j : ℕ) / 2, by omega⟩
    have hj_eq : j = t0.stepEven := by
      apply Fin.ext
      simp [Fin.stepEven, t0]
      omega
    have hneighbor : t0.stepOdd = ⟨(j : ℕ) + 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.stepOdd, t0]
      omega
    rw [Sum.eq.AddSumS]
    have h1 : ∀ t : Fin d, θ.rotary' j t.stepEven = if t0 = t then θ.cos t0 else 0 := by
      intro t
      rw [hj_eq]
      exact block_ee θ t0 t
    have h2 : ∀ t : Fin d, θ.rotary' j t.stepOdd = if t0 = t then -θ.sin t0 else 0 := by
      intro t
      rw [hj_eq]
      exact block_eo θ t0 t
    simp only [h1, h2, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hj_eq, hneighbor]
    simp only [GetElem.fin.comm x]
    dsimp only [t0]
    ring
  else
    rw [dite_eq_right hj]
    have hj1 : (j : ℕ) % 2 = 1 := by
      obtain h | h := Nat.mod_two_eq_zero_or_one (j : ℕ)
      · exact absurd h hj
      · exact h
    let t0 : Fin d := ⟨(j : ℕ) / 2, by omega⟩
    have hj_eq : j = t0.stepOdd := by
      apply Fin.ext
      simp [Fin.stepOdd, t0]
      omega
    have hneighbor : t0.stepEven = ⟨(j : ℕ) - 1, by omega⟩ := by
      apply Fin.ext
      simp [Fin.stepEven, t0]
      omega
    rw [Sum.eq.AddSumS]
    have h1 : ∀ t : Fin d, θ.rotary' j t.stepEven = if t0 = t then θ.sin t0 else 0 := by
      intro t
      rw [hj_eq]
      exact block_oe θ t0 t
    have h2 : ∀ t : Fin d, θ.rotary' j t.stepOdd = if t0 = t then θ.cos t0 else 0 := by
      intro t
      rw [hj_eq]
      exact block_oo θ t0 t
    simp only [h1, h2, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hj_eq, hneighbor]
    simp only [GetElem.fin.comm x]
    dsimp only [t0]
    ring


-- created on 2023-05-22
-- updated on 2026-12-11
