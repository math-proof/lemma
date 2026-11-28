import Lemma.Matrix.MulT_Rotary.eq.Rotary__Sub
import Lemma.Matrix.RotaryNeg.eq.TRotary
open Matrix
open scoped Matrix


/-- Multiplying two half-split rotations adds their angles: \(R(\alpha) R(\beta) = R(\alpha + \beta)\). -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  Matrix.rotary α * Matrix.rotary β = Matrix.rotary (α + β) := by
-- proof
  have h : Matrix.rotary α = (Matrix.rotary (-α))ᵀ := by
    simpa using RotaryNeg.eq.TRotary (-α)
  rw [h]
  rw [MulT_Rotary.eq.Rotary__Sub]
  congr 1
  rw [sub_neg_eq_add, add_comm]


-- created on 2026-11-28
