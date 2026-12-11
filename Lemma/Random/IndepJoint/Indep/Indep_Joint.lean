import Lemma.Random.IndepJoint.Indep_Joint.Indep
open ProbabilityTheory MeasureTheory Random


@[path]
private lemma main
  [MeasurableSpace Ω]
  [ReferenceMeasure α] [ReferenceMeasure β] [ReferenceMeasure γ]
  {π : Measure Ω} {x : Ω → α} {y : Ω → β} {z : Ω → γ} [SinglePSpace π x] [SinglePSpace π y] [SinglePSpace π z]
-- given
  (h₀ : x ⟂ᵢ[π] (y, z))
  (h₁ : y ⟂ᵢ[π] z) :
-- imply
  (x, y) ⟂ᵢ[π] z := by
-- proof
  have h : (y, x) ⟂ᵢ[π] z := IndepJoint.Indep_Joint.Indep h₁ h₀
  have hcomp : (x, y) = Prod.swap ∘ (y, x) := by
    funext ω; rfl
  rw [hcomp]
  exact h.comp measurable_swap measurable_id


-- created on 2026-09-19
-- updated on 2026-12-11
