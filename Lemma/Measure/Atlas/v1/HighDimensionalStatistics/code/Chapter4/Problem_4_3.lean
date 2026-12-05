module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter4.Problem_4_3
public import Notation.Algebra.Power
open Matrix Real Finset MeasureTheory Chapter4 Chapter4.Problem43


/--
[sq_le_of_abs_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Problem_4_3.lean)
-/
@[path]
private lemma main
  {x y : ℝ}
-- given
  (h : |x| ≤ y) :
-- imply
  x² ≤ y² := by
-- proof
  nlinarith [h, sq_abs x, sq_abs y, abs_nonneg x]

/--
[oracle_sv_error_sq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Problem_4_3.lean)
-/
@[path]
private lemma oracle_sv_error_sq_aux
  {sigmaHat sigmaStar τ : ℝ}
-- given
  (hperturb : |sigmaHat - sigmaStar| ≤ τ) :
-- imply
  ((sigmaHat + sigmaStar) / 2 - sigmaStar)² ≤ τ² / 4 := by
-- proof
  have h1 : (sigmaHat + sigmaStar) / 2 - sigmaStar = (sigmaHat - sigmaStar) / 2 := by ring
  rw [h1]
  have h2 : ((sigmaHat - sigmaStar) / 2)² = (sigmaHat - sigmaStar)² / 4 := by ring
  rw [h2]
  linarith [main hperturb]

/--
[problem_4_3_part2_closed_form](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter4/Problem_4_3.lean)
-/
@[path]
private lemma problem_4_3_part2_closed_form_aux
  {sigmaHat sigmaStar t : ℝ}
-- given
  (hnn_hat : sigmaHat ≥ 0)
  (hnn_star : sigmaStar ≥ 0)
  (ht : t = (sigmaHat - sigmaStar) / 2) :
-- imply
  max (sigmaHat - t) 0 = (sigmaHat + sigmaStar) / 2 := by
-- proof
  rw [ht]
  have h : sigmaHat - (sigmaHat - sigmaStar) / 2 =
    (sigmaHat + sigmaStar) / 2 := by ring
  rw [h]; exact max_eq_left (by linarith [hnn_hat, hnn_star])


lemma Chapter4.Problem43.sq_le_of_abs_le
  {x y : ℝ}
-- given
  (h : |x| ≤ y) :
-- imply
  x² ≤ y² :=
-- proof
  main h


lemma Chapter4.Problem43.oracle_sv_error_sq
  {sigmaHat sigmaStar τ : ℝ}
-- given
  (hperturb : |sigmaHat - sigmaStar| ≤ τ) :
-- imply
  ((sigmaHat + sigmaStar) / 2 - sigmaStar)² ≤ τ² / 4 :=
-- proof
  oracle_sv_error_sq_aux hperturb


lemma Chapter4.Problem43.problem_4_3_part2_closed_form
  {sigmaHat sigmaStar t : ℝ}
-- given
  (hnn_hat : sigmaHat ≥ 0)
  (hnn_star : sigmaStar ≥ 0)
  (ht : t = (sigmaHat - sigmaStar) / 2) :
-- imply
  max (sigmaHat - t) 0 = (sigmaHat + sigmaStar) / 2 :=
-- proof
  problem_4_3_part2_closed_form_aux hnn_hat hnn_star ht


-- created on 2026-10-23
-- updated on 2026-12-05
