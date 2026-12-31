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
  (h₀ : (i : ℕ) < d)
  (h₁ : (j : ℕ) < d)
  (θ : Fin d → ℝ) :
-- imply
  θ.rotary i j =
    θ.cos ⟨j, h₁⟩ * (Bool.toNat ((⟨i, h₀⟩ : Fin d) = ⟨j, h₁⟩) : ℝ) := by
-- proof
  rw [Rotary.eq.VstackHstackSSMulS_1]
  simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, dite_eq_left h₀, dite_eq_left h₁,
    vec_smul_apply, one_apply]
  rw [Delta.eq.Ite]
  push_cast
  by_cases h : (⟨i, h₀⟩ : Fin d) = ⟨j, h₁⟩ <;> simp [h]


-- created on 2026-11-28
-- updated on 2026-12-31
