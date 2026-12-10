import Lemma.Matrix.Rotary.eq.VstackHstackSSMulS_1
import Lemma.Nat.Delta.eq.Ite
open Fin Matrix Nat
open scoped Matrix


/-- The lower-right `d × d` block of the half-split rotary matrix is `cos θ` on the
diagonal and zero off it. -/
@[path]
private lemma main
  {d : ℕ}
  {i j : Fin (d + d)}
-- given
  (hi : d ≤ (i : ℕ))
  (hj : d ≤ (j : ℕ))
  (θ : Fin d → ℝ) :
-- imply
  θ.rotary i j =
    θ.cos ⟨(j : ℕ) - d, by omega⟩ *
      (KroneckerDelta (α := Fin d) ⟨(i : ℕ) - d, by omega⟩ ⟨(j : ℕ) - d, by omega⟩ : ℝ) := by
-- proof
  rw [Rotary.eq.VstackHstackSSMulS_1]
  simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, dite_eq_right (not_lt.mpr hi),
    dite_eq_right (not_lt.mpr hj), vec_smul_apply, one_apply]
  rw [Delta.eq.Ite]
  push_cast
  simp only [Fin.mk.injEq]
  by_cases h : (i : ℕ) - d = (j : ℕ) - d <;> simp [h]


-- created on 2026-11-28
-- updated on 2026-12-10
