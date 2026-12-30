module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open scoped NNReal ENNReal
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[uniform_boundedness](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/IntroductionToFunctionalAnalysis/code/UniformBoundedness.lean)
-/
@[path]
private lemma main
  {A : Type*}
  [NormedAddCommGroup V]
  [NormedSpace ℝ V]
  [CompleteSpace V]
  [NormedAddCommGroup W]
  [NormedSpace ℝ W]
  {T : A → V →L[ℝ] W}
-- given
  (h : ∀ v : V, ∃ C : ℝ, ∀ α : A, ‖T α v‖ ≤ C) :
-- imply
  ∃ C : ℝ, ∀ α : A, ‖T α‖ ≤ C := by
-- proof
  obtain ⟨C, hC⟩ := banach_steinhaus (E := V) (F := W) (g := T) h
  exact ⟨C, hC⟩


-- created on 2026-10-23
-- updated on 2026-12-30