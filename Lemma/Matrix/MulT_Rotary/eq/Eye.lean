import Lemma.Matrix.EqRotary01
import Lemma.Matrix.MulT_Rotary.eq.RotarySub
open Matrix Real
open scoped Matrix Real


/--
The half-split rotary matrix is orthogonal: `(R θ)ᵀ * R θ = 1`.
The interleaved counterpart is
[the same identity](?lemma=Matrix.MulT_Rotary'.eq.Eye).
-/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ) :
-- imply
  (θ.rotary)ᵀ * θ.rotary = 1 := by
-- proof
  rw [MulT_Rotary.eq.RotarySub]
  simp [EqRotary01]


-- created on 2023-06-16
-- updated on 2026-12-12
