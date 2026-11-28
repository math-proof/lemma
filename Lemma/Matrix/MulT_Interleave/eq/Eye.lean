import Lemma.Matrix.EqRotary01
import Lemma.Matrix.EqRotary'01
import Lemma.Matrix.Rotary'.eq.MulMul_Rotary
open Matrix
open scoped Matrix


/-- The interleave matrix has orthonormal columns: `Pᵀ * P = 1`. -/
@[path]
private lemma main
  {d : ℕ} :
-- imply
  (Matrix.interleave d)ᵀ * Matrix.interleave d = 1 := by
-- proof
  simpa [EqRotary01, EqRotary'01] using (Rotary'.eq.MulMul_Rotary (0 : Fin d → ℝ)).symm


-- created on 2026-11-28
