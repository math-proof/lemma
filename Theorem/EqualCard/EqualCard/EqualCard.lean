module
public import Abbrev.Analysis.Section_3_6
open Chapter3


@[trans]
public theorem Chapter3.SetTheory.Set.EqualCard.trans [SetTheory] {X Y Z : Chapter3.Set}
  (h₁ : EqualCard X Y) (h₂ : EqualCard Y Z) :
  EqualCard X Z := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨g ∘ f, _root_.Function.Bijective.comp hg hf⟩
