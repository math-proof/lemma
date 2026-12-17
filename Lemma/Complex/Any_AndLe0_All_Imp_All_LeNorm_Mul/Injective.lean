import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Syntax.LinearAlgebra.Matrix.Pow


/--
[Matrix_exists_const_forall_norm_le_mul_of_norm_sum_pow_smul_le](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_exists_const_forall_norm_le_mul_of_norm_sum_pow_smul_le.lean)
-/
@[path]
private lemma main
  {L : ℕ}
  {x : Fin L → ℂ}
-- given
  (h₀ : x.Injective) :
-- imply
  ∃ C : ℝ, C ≥ 0 ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] (v : Fin L → E) (B : ℝ),
      (∀ t : Fin L, ‖∑ m : Fin L, x[t] ^ (m : ℕ) • v[m]‖ ≤ B) → ∀ m : Fin L, ‖v[m]‖ ≤ C * B := by
-- proof
  classical
  set V : ℂ ^ [L, L] := Matrix.vandermonde x with hV
  have hdet : V.det ≠ 0 := by
    have h_inj := h₀
    rwa [hV, Matrix.det_vandermonde_ne_zero_iff]
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.2 hdet
  set W : ℂ ^ [L, L] := V⁻¹ with hW
  have hWV : W * V = 1 := by rw [hW]; exact V.nonsing_inv_mul hunit
  refine ⟨∑ m : Fin L, ∑ t : Fin L, ‖W m t‖, by positivity, ?_⟩
  intro E _ _ v B hB m
  have hrec : ∑ t : Fin L, W m t • (∑ m' : Fin L, x[t] ^ (m' : ℕ) • v[m']) = v[m] := by
    have : ∀ t m' : Fin L, x[t] ^ (m' : ℕ) = V t m' := fun t m' => by
      rw [hV]
      change x[t] ^ (m' : ℕ) = x t ^ (m' : ℕ)
      congr 1
    simp_rw [this, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have : ∀ m' : Fin L, ∑ t : Fin L, (W m t * V t m') • v[m'] = (W * V) m m' • v[m'] := fun m' => by
      rw [← Finset.sum_smul, Matrix.mul_apply]
    simp_rw [this, hWV, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB m)
  calc
    _ = ‖∑ t : Fin L, W m t • (∑ m' : Fin L, x[t] ^ (m' : ℕ) • v[m'])‖ := by rw [hrec]
    _ ≤ ∑ t : Fin L, ‖W m t • (∑ m' : Fin L, x[t] ^ (m' : ℕ) • v[m'])‖ := norm_sum_le _ _
    _ ≤ ∑ t : Fin L, ‖W m t‖ * B := Finset.sum_le_sum fun t _ => by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hB t) (norm_nonneg _)
    _ = (∑ t : Fin L, ‖W m t‖) * B := by rw [Finset.sum_mul]
    _ ≤ (∑ m : Fin L, ∑ t : Fin L, ‖W m t‖) * B := by
      apply mul_le_mul_of_nonneg_right _ hB0
      exact Finset.single_le_sum (f := fun m => ∑ t : Fin L, ‖W m t‖) (fun _ _ => by positivity) (Finset.mem_univ m)


-- created on 2026-10-05
-- updated on 2026-12-17
