import Lemma.Matrix.MulT_Rotary.eq.RotarySub
open Fin Matrix Real
open scoped Matrix Real


/-- If `R i j` is the plane rotary matrix at angles `i` and `j`, then transposing the matrix at
`(i', j')` and multiplying by the one at `(i, j)` gives the matrix at `(i - i', j - j')`. -/
@[path]
private lemma main
  {i' j' i j : ℤ}
  {R : ℤ → ℤ → ℝ ^ (4 × 4)}
-- given
  (h₀ : ∀ i j, R i j = (![(i : ℝ), (j : ℝ)]).rotary) :
-- imply
  (R i' j')ᵀ * R i j = R (i - i') (j - j') := by
-- proof
  rw [h₀ i' j', h₀ i j, h₀ (i - i') (j - j'), MulT_Rotary.eq.RotarySub]
  congr 1
  funext k
  fin_cases k
  all_goals simp


-- created on 2023-09-16
-- updated on 2026-12-13
