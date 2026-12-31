import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.ProjectionTheory.code.ProjectionSmoothing
open MeasureTheory MeasureTheory.Measure Metric Set Function Filter ProjectionSmoothing


/--
[sobolevNormSq_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/ProjectionSmoothing.lean)
-/
@[path]
private lemma sobolevNormSq_nonneg
  {s : ℝ}
  {g : ℝ → ℂ} :
-- imply
  0 ≤ sobolevNormSq s g := by
-- proof
  apply integral_nonneg
  intro ξ
  positivity

/--
[cauchy_schwarz_compact_support](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProjectionTheory/code/ProjectionSmoothing.lean)
-/
@[path]
private lemma cauchy_schwarz_compact_support
  {d : ℕ}
  {f : EuclideanSpace ℝ (Fin d) → ℂ}
-- given
  (hf_l2 : MemLp f 2 volume)
  (hf_supp : support f ⊆ closedBall 0 1) :
-- imply
  (∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ∂volume) ^ 2 ≤ (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal * ∫ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ^ 2 ∂volume := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
