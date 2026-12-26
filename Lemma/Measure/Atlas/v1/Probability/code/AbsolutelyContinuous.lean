module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MeasureTheory Measure


/--
[absolutelyContinuous_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/AbsolutelyContinuous.lean)
-/
@[path]
private lemma main
  {𝓕 : MeasurableSpace Ω}
  {μ ν : Measure Ω} :
-- imply
  ν ≪ μ ↔ ∀ A : Set Ω, μ A = 0 → ν A = 0 := by
-- proof
  constructor
  ·
    intro h A hA
    exact h hA
  ·
    intro h A hA
    exact h A hA

/--
[absolutelyContinuous_def](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/AbsolutelyContinuous.lean)
-/
public abbrev absolutelyContinuous_def := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-26
