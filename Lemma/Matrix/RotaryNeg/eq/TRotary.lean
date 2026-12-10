import Lemma.Matrix.RotaryOn__Neg.eq.TRotaryOn
open Matrix
open scoped Matrix


/-- Negating the angles transposes the half-split rotary matrix: \(R(-\theta) = R(\theta)^{\mathsf{T}}\). -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (φ : Fin d → ℝ) :
-- imply
  Function.rotary (-φ) = (φ.rotary)ᵀ := by
-- proof
  simpa [Function.rotary] using RotaryOn__Neg.eq.TRotaryOn (u := Fin.castAdd d) (v := Fin.natAdd d) φ


-- created on 2026-11-28
-- updated on 2026-12-10
