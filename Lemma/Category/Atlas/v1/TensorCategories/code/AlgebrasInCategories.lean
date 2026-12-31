import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.TensorCategories.code.AlgebrasInCategories.Part4
open CategoryTheory CategoryTheory.RightMod_


/--
[hom_ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/AlgebrasInCategories.lean)
-/
@[path]
private lemma hom_ext_eq
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  {A : C}
  [MonObj A]
  {M N : RightMod_ A}
  {f₁ f₂ : M ⟶ N}
-- given
  (h : f₁.hom = f₂.hom) :
-- imply
  f₁ = f₂ := by
-- proof
  sorry
private lemma id_hom'_eq
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  {A : C}
  [MonObj A]
  {M : RightMod_ A} :
-- imply
  (𝟙 M : M ⟶ M).hom = 𝟙 M.X := by
-- proof
  sorry
private lemma comp_hom'_eq
  {C : Type u}
  [Category.{v} C]
  [MonoidalCategory C]
  {A : C}
  [MonObj A]
  {M N K : RightMod_ A}
  {f : M ⟶ N}
  {g : N ⟶ K} :
-- imply
  (f ≫ g).hom = f.hom ≫ g.hom := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
