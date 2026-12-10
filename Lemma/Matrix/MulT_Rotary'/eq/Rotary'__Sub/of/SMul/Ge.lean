import Lemma.Matrix.MulT_Rotary'.eq.Rotary'__Sub
import Def.FunctionFin_Real.Matrix_Fin_Real
open Matrix
open scoped Matrix


/-- Per-offset form: for `t ≤ k` the transposed rotation at offset `t`, multiplied by the
rotation at offset `k`, is the rotation at the relative offset `k - t`. -/
@[path]
private lemma main
  {d k t : ℕ}
-- given
  (h : t ≤ k)
  (τ : Fin d → ℝ) :
-- imply
  (Function.rotary' (((t : ℕ) : ℝ) • τ))ᵀ * Function.rotary' (((k : ℕ) : ℝ) • τ) =
    Function.rotary' (((k - t : ℕ) : ℝ) • τ) := by
-- proof
  rw [MulT_Rotary'.eq.Rotary'__Sub]
  congr 1
  rw [← sub_smul, Nat.cast_sub h]


-- created on 2023-09-16
-- updated on 2026-12-10
