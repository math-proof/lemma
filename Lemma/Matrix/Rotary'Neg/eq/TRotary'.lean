import Lemma.Matrix.RotaryOn__Neg.eq.TRotaryOn
import Def.FunctionFin_Real.Matrix_Fin_Real
import Def.Fin.FinAdd
open Matrix
open scoped Matrix


/-- Negating the angles transposes the interleaved rotary matrix: \(R(-\theta) = R(\theta)^{\mathsf{T}}\). -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (φ : Fin d → ℝ) :
-- imply
  Function.rotary' (-φ) = (φ.rotary')ᵀ := by
-- proof
  simpa [Function.rotary'] using RotaryOn__Neg.eq.TRotaryOn (u := Fin.stepEven) (v := Fin.stepOdd) φ


-- created on 2026-11-26
-- updated on 2026-12-10