module
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[uniform_continuous_on_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/ContinuousFunctions/UniformContinuity.lean)
-/
@[path]
private lemma main
  {f : ℝ → ℝ}
  {S : Set ℝ} :
-- imply
  UniformContinuousOn f S ↔ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, |x - y| < δ → |f x - f y| < ε := by
-- proof
  simp only [Metric.uniformContinuousOn_iff, Real.dist_eq]

/--
[uniform_continuous_on_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/ContinuousFunctions/UniformContinuity.lean)
-/
public abbrev Real_Analysis.uniform_continuous_on_iff := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
