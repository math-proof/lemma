import Lemma.Matrix.EqRotary'01
import Lemma.Matrix.MulT_Rotary'.eq.Rotary'__Sub
open Matrix
open scoped Matrix


/-- The interleaved rotary matrix is orthogonal: `(R' θ)ᵀ * R' θ = 1`. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  (Matrix.rotary' θ)ᵀ * Matrix.rotary' θ = 1 := by
-- proof
  rw [MulT_Rotary'.eq.Rotary'__Sub]
  simp [EqRotary'01]


-- created on 2023-06-16
