import Lemma.Real.Mul_Rotary.eq.RotaryAdd
import Lemma.Matrix.RotaryNeg.eq.TRotary
open Matrix Real
open scoped Matrix Real


/-- Left-transposing a half-plane rotation multiplies the angles:
`(R α)ᵀ * R β = R (β - α)`. It follows from
[additivity of the angles](?lemma=Real.Mul_Rotary.eq.RotaryAdd) and
[transposing by negating](?lemma=Matrix.RotaryNeg.eq.TRotary). See also the
[interleaved counterpart](?lemma=Matrix.MulT_Rotary'.eq.Rotary'Sub). -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  (α.rotary)ᵀ * β.rotary = (β - α).rotary := by
-- proof
  rw [← (RotaryNeg.eq.TRotary α), Mul_Rotary.eq.RotaryAdd]
  congr 1
  rw [sub_eq_add_neg, add_comm]


-- created on 2023-09-16
-- updated on 2026-12-12
