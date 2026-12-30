module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.Probability.code.ExistRegularCondProb
open MeasureTheory ProbabilityTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exists_regularConditionalDistribution](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/ExistRegularCondProb.lean)
-/
@[path]
private lemma main
  [MeasurableSpace Ω]
  [StandardBorelSpace Ω]
  [Nonempty Ω]
  {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β}
  {μ : Measure α}
  [IsFiniteMeasure μ]
  {X : α → β}
  {Y : α → Ω}
-- given
  (hX : Measurable X)
  (hY : Measurable Y) :
-- imply
  ∃ κ : Kernel β Ω, IsRegularConditionalDistribution κ Y X μ :=
-- proof
  ⟨condDistrib Y X μ, condDistrib_isRegularConditionalDistribution hX hY⟩


-- created on 2026-10-23
-- updated on 2026-12-30