import Lemma.Matrix.MulT_Rotary'.eq.Rotary'__Sub
open Matrix
open scoped Matrix


/-- Per-offset form: for `t ≤ k` the transposed rotation at offset `t`, multiplied by the
rotation at offset `k`, is the rotation at the relative offset `k - t`. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  {k t : ℕ}
  (h : t ≤ k)
  (τ : Fin d → ℝ) :
-- imply
  (Matrix.rotary' (((t : ℕ) : ℝ) • τ))ᵀ * Matrix.rotary' (((k : ℕ) : ℝ) • τ) =
    Matrix.rotary' (((k - t : ℕ) : ℝ) • τ) := by
-- proof
  rw [MulT_Rotary'.eq.Rotary'__Sub]
  congr 1
  rw [← sub_smul, Nat.cast_sub h]


-- created on 2026-11-28
