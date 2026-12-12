import Lemma.Matrix.EqRotary'01
import Lemma.Matrix.MulT_Rotary'.eq.Rotary'Sub
import Def.FunctionFin_Real.Matrix_Fin_Real
open Matrix Real
open scoped Matrix Real


/-- The interleaved rotary matrix is orthogonal: `(R' θ)ᵀ * R' θ = 1`. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  (θ.rotary')ᵀ * θ.rotary' = 1 := by
-- proof
  rw [MulT_Rotary'.eq.Rotary'Sub]
  simp [EqRotary'01]


-- created on 2023-06-16
-- updated on 2026-12-11
