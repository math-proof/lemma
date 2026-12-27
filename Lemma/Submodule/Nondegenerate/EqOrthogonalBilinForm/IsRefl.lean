module
public import Mathlib
public import Initialize.Tactic.Attr.Basic


/--
[nondegenerate_of_orthogonal_top_eq_bot](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/BilinFormComplementation.lean)
-/
@[path]
private lemma main
  [Field k]
  [AddCommGroup V]
  [Module k V]
  {B : LinearMap.BilinForm k V}
-- given
  (h₀ : B.IsRefl)
  (h₁ : LinearMap.BilinForm.orthogonal B ⊤ = ⊥) :
-- imply
  B.Nondegenerate :=
-- proof
  h₀.nondegenerate_iff_separatingLeft.mpr
    (LinearMap.separatingLeft_iff_ker_eq_bot.mpr
      (by rwa [LinearMap.BilinForm.orthogonal_top_eq_ker h₀] at h₁))

/--
[orthogonal_top_eq_bot_of_nondegenerate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/BilinFormComplementation.lean)
-/
@[path]
private lemma orthogonal_top_eq_bot_of_nondegenerate
  [Field k]
  [AddCommGroup V]
  [Module k V]
  {B : LinearMap.BilinForm k V}
-- given
  (h₀ : B.IsRefl)
  (h₁ : B.Nondegenerate) :
-- imply
  LinearMap.BilinForm.orthogonal B ⊤ = ⊥ := by
-- proof
  simpa only [LinearMap.BilinForm.orthogonal_top_eq_ker h₀] using h₁.ker_eq_bot

/--
[isCompl_span_singleton_orthogonal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/BilinFormComplementation.lean)
-/
@[path]
private lemma isCompl_span_singleton_orthogonal
  [Field k]
  [AddCommGroup V]
  [Module k V]
  {B : LinearMap.BilinForm k V}
  {x : V}
-- given
  (h₀ : B x x ≠ 0) :
-- imply
  IsCompl (k ∙ x) (LinearMap.BilinForm.orthogonal B (k ∙ x)) :=
-- proof
  LinearMap.BilinForm.isCompl_span_singleton_orthogonal h₀

/--
[restrict_nondegenerate_orthogonal_spanSingleton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/BilinFormComplementation.lean)
-/
@[path]
private lemma restrict_nondegenerate_orthogonal_spanSingleton
  [Field k]
  [AddCommGroup V]
  [Module k V]
  {B : LinearMap.BilinForm k V}
  {x : V}
-- given
  (h₀ : B.IsRefl)
  (h₁ : LinearMap.BilinForm.orthogonal B ⊤ = ⊥)
  (h₂ : B x x ≠ 0) :
-- imply
  (LinearMap.BilinForm.restrict B (LinearMap.BilinForm.orthogonal B (k ∙ x))).Nondegenerate :=
-- proof
  LinearMap.BilinForm.restrict_nondegenerate_orthogonal_spanSingleton B
    (main h₀ h₁) h₀ h₂

/--
[orthogonal_isCompl_of_restrict_nondegenerate](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/GeometricAlgebra/BilinFormComplementation.lean)
-/
@[path]
private lemma orthogonal_isCompl_of_restrict_nondegenerate
  [Field k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {B : LinearMap.BilinForm k V}
  {S : Submodule k V}
-- given
  (h₀ : ∀ x y : V, B x y = 0 → B y x = 0)
  (h₁ : (LinearMap.BilinForm.restrict B S).Nondegenerate) :
-- imply
  IsCompl S (LinearMap.BilinForm.orthogonal B S) :=
-- proof
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate h₀ h₁


-- created on 2026-10-23
-- updated on 2026-12-21
