import Lemma.Matrix.MulT_Rotary.eq.Eye
import Lemma.Matrix.RotaryNeg.eq.TRotary
open Matrix
open scoped Matrix


/-- Negating the angles and multiplying by the original half-split rotation gives the
identity: \(R(-\alpha) R(\alpha) = 1\). -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α : Fin d → ℝ) :
-- imply
  Function.rotary (-α) * α.rotary = 1 := by
-- proof
  rw [RotaryNeg.eq.TRotary]
  apply MulT_Rotary.eq.Eye


-- created on 2026-11-28
-- updated on 2026-12-10
