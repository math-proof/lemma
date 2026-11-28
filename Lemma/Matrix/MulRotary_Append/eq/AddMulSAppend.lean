import Lemma.Matrix.Rotary.eq.VstackHstackSSMulS_1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.Basic
open Fin Matrix
open scoped Matrix
set_option maxHeartbeats 400000


/-- Applying the half-split rotary matrix to a concatenated vector rotates each half:
the first half mixes with the negated second half through `sin θ`, and the second half
mixes with the first half. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ x0 x1 : Fin d → ℝ) :
-- imply
  Matrix.rotary θ *ᵥ Fin.append x0 x1 =
    Fin.append x0 x1 * (Fin.append θ θ).cos +
      Fin.append (fun a => -x1[a]) x0 * (Fin.append θ θ).sin := by
-- proof
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  ·
    have h00 : ∀ b : Fin d,
        Matrix.rotary θ (a.castAdd d) (b.castAdd d) = if a = b then θ.cos a else 0 := by
      intro b
      rw [Rotary.eq.VstackHstackSSMulS_1]
      simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, vec_smul_apply, one_apply]
      by_cases h : a = b <;> simp [h]
    have h01 : ∀ b : Fin d,
        Matrix.rotary θ (a.castAdd d) (b.natAdd d) = if a = b then -θ.sin a else 0 := by
      intro b
      have hb : ¬ ((b.natAdd d : Fin (d + d)) : ℕ) < d := by
        simp only [Fin.val_natAdd]
        omega
      rw [Rotary.eq.VstackHstackSSMulS_1]
      simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, dite_eq_right hb, vec_smul_apply,
        one_apply]
      by_cases h : a = b <;> simp [h]
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_add]
    simp only [Pi.mul_apply, Pi.add_apply, Fin.append_left, Fin.append_right, h00, h01, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.cos, Function.sin]
    simp only [_root_.getElem_fin x1]
    ring
  ·
    have h10 : ∀ b : Fin d,
        Matrix.rotary θ (a.natAdd d) (b.castAdd d) = if a = b then θ.sin a else 0 := by
      intro b
      have ha : ¬ ((a.natAdd d : Fin (d + d)) : ℕ) < d := by
        simp only [Fin.val_natAdd]
        omega
      rw [Rotary.eq.VstackHstackSSMulS_1]
      simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, dite_eq_right ha, vec_smul_apply,
        one_apply]
      by_cases h : a = b <;> simp [h]
    have h11 : ∀ b : Fin d,
        Matrix.rotary θ (a.natAdd d) (b.natAdd d) = if a = b then θ.cos a else 0 := by
      intro b
      have ha : ¬ ((a.natAdd d : Fin (d + d)) : ℕ) < d := by
        simp only [Fin.val_natAdd]
        omega
      have hb : ¬ ((b.natAdd d : Fin (d + d)) : ℕ) < d := by
        simp only [Fin.val_natAdd]
        omega
      rw [Rotary.eq.VstackHstackSSMulS_1]
      simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, dite_eq_right ha, dite_eq_right hb,
        vec_smul_apply, one_apply]
      by_cases h : a = b <;> simp [h]
    simp only [mulVec, dotProduct]
    rw [Fin.sum_univ_add]
    simp only [Pi.mul_apply, Pi.add_apply, Fin.append_left, Fin.append_right, h10, h11, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Function.cos, Function.sin]
    ring


-- created on 2026-11-28
