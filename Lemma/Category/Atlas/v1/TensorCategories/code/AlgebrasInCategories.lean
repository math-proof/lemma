import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.TensorCategories.code.AlgebrasInCategories.Part4
open CategoryTheory CategoryTheory.RightMod_


/--
[hom_ext](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/AlgebrasInCategories.lean)
-/
@[path]
private lemma main
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : C} [MonObj A]
  {M N : RightMod_ A}
  {f₁ f₂ : M ⟶ N}
-- given
  (h : f₁.hom = f₂.hom) :
-- imply
  f₁ = f₂ :=
-- proof
  RightMod_.hom_ext f₁ f₂ h


-- created on 2026-10-23
-- updated on 2027-01-01
