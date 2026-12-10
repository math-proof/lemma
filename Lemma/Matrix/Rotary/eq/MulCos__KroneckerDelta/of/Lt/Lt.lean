import Lemma.Matrix.Rotary.eq.VstackHstackSSMulS_1
import Lemma.Nat.Delta.eq.Ite
open Fin Matrix Nat
open scoped Matrix


/-- The upper-left `d × d` block of the half-split rotary matrix is `cos θ` on the
diagonal and zero off it. -/
@[path]
private lemma main
  {d : ℕ}
  {i j : Fin (d + d)}
-- given
  (hi : (i : ℕ) < d)
  (hj : (j : ℕ) < d)
  (θ : Fin d → ℝ) :
-- imply
  θ.rotary i j =
    θ.cos ⟨j, hj⟩ * (KroneckerDelta (α := Fin d) ⟨i, hi⟩ ⟨j, hj⟩ : ℝ) := by
-- proof
  rw [Rotary.eq.VstackHstackSSMulS_1]
  simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, dite_eq_left hi, dite_eq_left hj,
    vec_smul_apply, one_apply]
  rw [Delta.eq.Ite]
  push_cast
  by_cases h : (⟨i, hi⟩ : Fin d) = ⟨j, hj⟩ <;> simp [h]


-- created on 2026-11-28
-- updated on 2026-12-10
