module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.TensorCategories.code.ExactModuleCategory.Part4
public import Lemma.Category.Atlas.v1.TensorCategories.code.ExactModuleCategory
open CategoryTheory Category MonoidalCategory LeftModCat
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[proposition_2_7_7](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/Proposition_2_7_7.lean)
-/
@[path]
private lemma main
  {C : Type u₁}
  [Category.{v₁} C]
  [MonoidalCategory C]
  {M : Type u₂}
  [Category.{v₂} M]
  [ExactModuleCategory C M]
  [Abelian M]
  [EnoughProjectives M]
  {I : Type*}
  {repr : I → M}
-- given
  (repr_simple : ∀ i, Simple (repr i))
  (classification : ∀ (X : M), Simple X → ∃! i, IrrRelated C M (repr i) X) :
-- imply
  ((∀ (N : M), ∃ i, AllSimpleSubquotientsInClass' C (repr i) N) ∧ (∀ (i : I) (N : M) (L : C), AllSimpleSubquotientsInClass' C (repr i) N → AllSimpleSubquotientsInClass' C (repr i) (L ⊗ᵐ N))) ∧ (∀ (i : I) (P : C) (_ : Projective P) (N : M), AllSimpleSubquotientsInClass' C (repr i) N → AllSimpleSubquotientsInClass' C (repr i) (P ⊗ᵐ N) ∧ Projective (P ⊗ᵐ N)) :=
-- proof
  Proposition_2_7_7 I repr repr_simple classification


-- created on 2026-10-23
-- updated on 2026-12-30