module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part4
public import Lemma.Category.Atlas.v1.TensorCategories.code.ExactModuleCategory
open Category MonoidalCategory LeftModCat Limits
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[Lemma_2_7_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/ExactModuleProjectives.lean)
-/
@[path]
private lemma main
  {C : Type u₁}
  [Category.{v₁} C]
  [MonoidalCategory C]
  {M : Type u₂}
  [Category.{v₂} M]
  [ExactModuleCategory C M]
  [EnoughProjectives C]
-- given
  (hEpi : ∀ {X Y : C} (f : X ⟶ Y) (N : M), Epi f → Epi (f ▷ᵐ N)) :
-- imply
  EnoughProjectives M :=
-- proof
  ExactModuleCategory.enoughProjectives_of_exact hEpi


-- created on 2026-10-23
-- updated on 2026-12-30