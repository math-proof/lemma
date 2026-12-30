module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Class.v1.Atlas.TensorCategories.code.SurjectiveTensorFunctor
open CategoryTheory CategoryTheory.Limits MonoidalCategory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[projective_is_injective_in_finite_tensor_category](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/SurjectiveTensorFunctor.lean)
-/
@[path]
private lemma main
  {D : Type u₁}
  [Category.{v₁} D]
  [ProjectiveIsInjective D]
  {Q : D}
-- given
  (hQ : Projective Q) :
-- imply
  Injective Q :=
-- proof
  ProjectiveIsInjective.injective_of_projective Q hQ

/--
[isZero_of_no_nonzero_projective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/SurjectiveTensorFunctor.lean)
-/
@[path]
private lemma isZero_of_no_nonzero_projective_path
  {D : Type u₁}
  [Category.{v₁} D]
  [Abelian D]
  [EnoughProjectives D]
  {X : D}
-- given
  (h : ∀ (Q : D), Projective Q → IsZero Q) :
-- imply
  IsZero X :=
-- proof
  IsZero.of_epi (Projective.π X) (h _ (Projective.projective_over X))


/--
[projective_is_injective_in_finite_tensor_category](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/SurjectiveTensorFunctor.lean)
-/
public abbrev Category.Atlas.v1.TensorCategories.code.SurjectiveTensorFunctor.projective_is_injective_in_finite_tensor_category := @_root_.main


/--
[isZero_of_no_nonzero_projective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/SurjectiveTensorFunctor.lean)
-/
public abbrev isZero_of_no_nonzero_projective := @_root_.isZero_of_no_nonzero_projective_path


-- created on 2026-10-23
-- updated on 2026-12-30