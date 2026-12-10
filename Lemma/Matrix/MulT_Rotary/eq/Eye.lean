import Lemma.Matrix.EqRotary01
import Lemma.Matrix.MulT_Rotary.eq.Rotary__Sub
open Matrix
open scoped Matrix


/-- The half-split rotary matrix is orthogonal: `(R θ)ᵀ * R θ = 1`. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  (θ.rotary)ᵀ * θ.rotary = 1 := by
-- proof
  rw [MulT_Rotary.eq.Rotary__Sub]
  simp [EqRotary01]


-- created on 2023-06-16
-- updated on 2026-12-10
