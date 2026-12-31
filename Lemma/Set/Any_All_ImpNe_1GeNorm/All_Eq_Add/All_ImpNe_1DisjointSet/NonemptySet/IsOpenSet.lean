module
public import Initialize.Tactic.Attr.Basic
public import Structure.AffineWeylGroup.AffineWeylGroupData.AffineReflectionGroup.EqArrangementReflGroupAffineArrangementData.EqLinearPartGroupReflGroupWeylGroupData
open Set AffineReflectionGroup AffineWeylGroup AffineWeylGroupData
open scoped InnerProductSpace
public section


/--
[translation_subgroup_discrete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/AffineCoxeter/AffineWeylBook.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {W : AffineReflectionGroup E}
  {C : W.Alcove}
-- given
  (h₀ : IsOpen C.set)
  (h₁ : C.set.Nonempty)
  (h₂ : ∀ w ∈ W.TranslationSubgroup, w ≠ 1 → Disjoint C.set ((w : AffineIsometryEquiv ℝ E E) '' C.set))
  (h₃ : ∀ w ∈ W.TranslationSubgroup, ∀ y : E, (w : AffineIsometryEquiv ℝ E E) y = y + (w : AffineIsometryEquiv ℝ E E) 0) :
-- imply
  ∃ ε > 0, ∀ w ∈ W.TranslationSubgroup, w ≠ 1 → ‖((w : AffineIsometryEquiv ℝ E E) 0 : E)‖ ≥ ε := by
-- proof
  obtain ⟨x0, hx0⟩ := h₁
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp h₀ x0 hx0
  refine ⟨ε, hε_pos, ?_⟩
  intro w hw hw_ne
  by_contra h_small
  push Not at h_small
  apply Set.disjoint_iff.mp (h₂ w hw hw_ne)
  exact ⟨hball (by rwa [Metric.mem_ball, dist_eq_norm, h₃ w hw x0, add_sub_cancel_left]),
    x0, hx0, rfl⟩


lemma AffineReflectionGroup.translation_subgroup_discrete
  [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]
  {W : AffineReflectionGroup E}
  {C : W.Alcove}
-- given
  (h₀ : IsOpen C.set)
  (h₁ : C.set.Nonempty)
  (h₂ : ∀ w ∈ W.TranslationSubgroup, w ≠ 1 → Disjoint C.set ((w : AffineIsometryEquiv ℝ E E) '' C.set))
  (h₃ : ∀ w ∈ W.TranslationSubgroup, ∀ y : E, (w : AffineIsometryEquiv ℝ E E) y = y + (w : AffineIsometryEquiv ℝ E E) 0) :
-- imply
  ∃ ε > 0, ∀ w ∈ W.TranslationSubgroup, w ≠ 1 → ‖((w : AffineIsometryEquiv ℝ E E) 0 : E)‖ ≥ ε :=
-- proof
  main h₀ h₁ h₂ h₃


-- created on 2026-10-23
-- updated on 2026-12-31
