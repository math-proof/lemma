import Lemma.Matrix.Rotary.eq.VstackHstackSSMulS_1
import Lemma.Nat.Delta.eq.Ite
open Fin Matrix Nat
open scoped Matrix


/-- The upper-right `d × d` block of the half-split rotary matrix is `-sin θ` on the
diagonal and zero off it. -/
@[path]
private lemma main
  {d : ℕ}
  {i j : Fin (d + d)}
-- given
  (h₀ : (i : ℕ) < d)
  (h₁ : d ≤ (j : ℕ))
  (θ : Fin d → ℝ) :
-- imply
  θ.rotary i j =
    -θ.sin ⟨(j : ℕ) - d, by omega⟩ *
      (Bool.toNat ((⟨i, h₀⟩ : Fin d) = ⟨(j : ℕ) - d, by omega⟩) : ℝ) := by
-- proof
  rw [Rotary.eq.VstackHstackSSMulS_1]
  simp only [Matrix.vstack, Matrix.hstack, Matrix.of_apply, dite_eq_left h₀,
    dite_eq_right (not_lt.mpr h₁), vec_smul_apply, one_apply]
  rw [Delta.eq.Ite]
  push_cast
  simp only [Fin.mk.injEq]
  by_cases h : (i : ℕ) = (j : ℕ) - d <;> simp [h]


-- created on 2026-11-28
-- updated on 2026-12-31
