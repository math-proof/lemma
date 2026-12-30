module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.Lec7ClosedProductSubvariety
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Lec7ClosedProductSubvariety
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lemma16_tensorProduct_map_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ClosedProductSubvariety.lean)
-/
@[path]
private lemma main
  [CommSemiring R]
  [AddCommMonoid M]
  [Module R M]
  [AddCommMonoid N]
  [Module R N]
  [AddCommMonoid M']
  [Module R M']
  [AddCommMonoid N']
  [Module R N']
  {f : M →ₗ[R] M'}
  {g : N →ₗ[R] N'}
-- given
  (hf : Function.Surjective f)
  (hg : Function.Surjective g) :
-- imply
  Function.Surjective (TensorProduct.map f g) :=
-- proof
  TensorProduct.map_surjective hf hg


/--
[lemma16_tensorProduct_map_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ClosedProductSubvariety.lean)
-/
public abbrev Lec7ClosedProductSubvariety.lemma16_tensorProduct_map_surjective := @_root_.main



/--
[lemma16_algebra_tensorProduct_map_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ClosedProductSubvariety.lean)
-/
@[path]
private lemma lemma16_algebra_tensorProduct_map_surjective_path
  [CommSemiring R]
  [CommSemiring A₁]
  [CommSemiring B₁]
  [CommSemiring A₂]
  [CommSemiring B₂]
  [Algebra R A₁]
  [Algebra R B₁]
  [Algebra R A₂]
  [Algebra R B₂]
  {φ : A₁ →ₐ[R] B₁}
  {ψ : A₂ →ₐ[R] B₂}
-- given
  (hφ : Function.Surjective φ)
  (hψ : Function.Surjective ψ) :
-- imply
  Function.Surjective (Algebra.TensorProduct.map φ ψ) :=
-- proof
  TensorProduct.map_surjective hφ hψ


/--
[lemma16_algebra_tensorProduct_map_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ClosedProductSubvariety.lean)
-/
public abbrev Lec7ClosedProductSubvariety.lemma16_algebra_tensorProduct_map_surjective := @_root_.lemma16_algebra_tensorProduct_map_surjective_path



/--
[lemma16_closed_product_subvariety](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ClosedProductSubvariety.lean)
-/
@[path]
private lemma lemma16_closed_product_subvariety_path
  {X₁ X₂ Y₁ Y₂ : Scheme}
  {i₁ : X₁ ⟶ Y₁}
  {i₂ : X₂ ⟶ Y₂}
  [IsClosedImmersion i₁]
  [IsClosedImmersion i₂] :
-- imply
  IsClosedImmersion (Limits.prod.map i₁ i₂) := by
-- proof
  have h_eq : Limits.prod.map i₁ i₂ =
    Limits.prod.map i₁ (𝟙 X₂) ≫ Limits.prod.map (𝟙 Y₁) i₂ := by
    simp [Limits.prod.map_map]
  rw [h_eq]
  exact IsClosedImmersion.comp _ _


-- created on 2026-10-23
-- updated on 2026-12-30