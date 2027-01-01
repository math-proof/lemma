import Mathlib
import Initialize.Tactic.Attr.Basic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/--
[AlgebraicGeometry_isPullback_of_iSup_eq_top](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_AlgebraicGeometry_isPullback_of_iSup_eq_top.lean)
-/

private lemma  isPullback_of_iSup_eq_top {P X Y Z : Scheme.{u}} (h₀ : P ⟶ X) (h₁ : P ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z)
    {ι : Type v} (U : ι → X.Opens) (h₂ : ⨆ i, U i = ⊤)
    (h : ∀ i, IsPullback (h₀ ∣_ U i) ((h₀ ⁻¹ᵁ U i).ι ≫ h₁) ((U i).ι ≫ f) g) :
    IsPullback h₀ h₁ f g := by
  let 𝒰 : X.OpenCover := X.openCoverOfIsOpenCover U h₂
  refine Scheme.isPullback_of_openCover h₀ h₁ f g 𝒰 fun i => ?_

  refine (h i).of_iso' (pullbackRestrictIsoRestrict h₀ (U i)) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom]
    exact pullbackRestrictIsoRestrict_hom_morphismRestrict h₀ (U i)
  · simp only [Iso.refl_hom, Category.comp_id, ← Category.assoc]
    congr 1
    exact pullbackRestrictIsoRestrict_hom_ι h₀ (U i)
  · simp only [Iso.refl_hom, Category.comp_id]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
@[path]
private lemma main
  {P X Y Z : Scheme.{u}}
  {h₀ : P ⟶ X}
  {h₁ : P ⟶ Y}
  {f : X ⟶ Z}
  {g : Y ⟶ Z}
  {ι : Type v}
  {U : ι → X.Opens}
-- given
  (h₂ : ⨆ i, U i = ⊤)
  (h : ∀ i, IsPullback (h₀ ∣_ U i) ((h₀ ⁻¹ᵁ U i).ι ≫ h₁) ((U i).ι ≫ f) g) :
-- imply
  IsPullback h₀ h₁ f g :=
-- proof
  isPullback_of_iSup_eq_top h₀ h₁ f g U h₂ h


-- created on 2026-10-05
-- updated on 2027-01-01
