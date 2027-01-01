import Def.v1.Atlas.TensorCategories.code.FrobeniusPerron
open Real FusionRing
open scoped Matrix


/--
[proposition_1_45_15](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_1_45_15.lean)
-/
@[path]
private lemma main
  [DecidableEq ι]
  [Fintype ι]
  [Nonempty ι]
  {B : Matrix ι ι ℕ}
  {ev : ℝ}
  {v w : ι → ℝ}
-- given
  (hv_pos : ∀ i, v i > 0)
  (hv_eig : (B.map (Nat.cast : ℕ → ℝ)).mulVec v = ev • v)
  (hw_pos : ∀ i, w i > 0)
  (hw_eig : (B.map (Nat.cast : ℕ → ℝ) * (B.map (Nat.cast : ℕ → ℝ)).transpose).mulVec w = ev ^ 2 • w)
  (hPF : ∀ μ : ℂ, IsComplexEigenvalue (B.map (Nat.cast : ℕ → ℝ)) μ → ‖μ‖ ≤ ev)
  (hev_lt : ev < 2) :
-- imply
  ∃ n : ℕ, n ≥ 2 ∧ ev = 2 * cos (π / n) :=
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2027-01-01
