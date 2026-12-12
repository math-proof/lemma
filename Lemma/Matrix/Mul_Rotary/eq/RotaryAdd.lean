import Lemma.Real.MulT_Rotary.eq.RotarySub
import Lemma.Matrix.RotaryNeg.eq.TRotary
open Matrix Real
open scoped Matrix Real


/--
Multiplying two half-split rotations adds their angles: \(R(\alpha) R(\beta) = R(\alpha + \beta)\).
The same holds for interleaved rotations, by
[negating the interleaved rotation](?lemma=Matrix.Rotary'Neg.eq.TRotary') and
[its transposed product](?lemma=Real.MulT_Rotary'.eq.Rotary'Sub).
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  α.rotary * β.rotary = (α + β).rotary := by
-- proof
  have h : α.rotary = ((-α).rotary)ᵀ := by
    simpa using RotaryNeg.eq.TRotary (-α)
  rw [h]
  rw [MulT_Rotary.eq.RotarySub]
  congr 1
  rw [sub_neg_eq_add, add_comm]


-- created on 2026-11-28
-- updated on 2026-12-12
