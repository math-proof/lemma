import Lemma.Matrix.Rotary'Neg.eq.TRotary'
import Lemma.Real.Mul_Rotary'.eq.Rotary'Add
open Matrix Real
open scoped Matrix Real


/-- Left-transposing an interleaved rotation multiplies the angles:
`(R' α)ᵀ * R' β = R' (β - α)`. It follows from
[additivity of the angles](?lemma=Real.Mul_Rotary'.eq.Rotary'Add) and
[transposing by negating](?lemma=Matrix.Rotary'Neg.eq.TRotary'). -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (α β : Fin d → ℝ) :
-- imply
  (α.rotary')ᵀ * β.rotary' = (β - α).rotary' := by
-- proof
  rw [← (Rotary'Neg.eq.TRotary' α), Mul_Rotary'.eq.Rotary'Add]
  congr 1
  rw [sub_eq_add_neg, add_comm]


-- created on 2023-09-16
-- updated on 2026-12-12
