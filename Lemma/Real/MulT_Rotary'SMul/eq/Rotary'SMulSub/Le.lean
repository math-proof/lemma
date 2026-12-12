import Lemma.Matrix.MulT_Rotary'.eq.Rotary'Sub
open Matrix Real
open scoped Matrix Real


/-- Per-offset form: for `t ≤ k` the transposed rotation at offset `t`, multiplied by the
rotation at offset `k`, is the rotation at the relative offset `k - t`. -/
@[path]
private lemma main
  {d k t : ℕ}
-- given
  (h : t ≤ k)
  (τ : Fin d → ℝ) :
-- imply
  ((((t : ℕ) : ℝ) • τ).rotary')ᵀ * (((k : ℕ) : ℝ) • τ).rotary' =
    (((k - t : ℕ) : ℝ) • τ).rotary' := by
-- proof
  rw [MulT_Rotary'.eq.Rotary'Sub]
  congr 1
  rw [← sub_smul, Nat.cast_sub h]


-- created on 2023-09-16
-- updated on 2026-12-11
