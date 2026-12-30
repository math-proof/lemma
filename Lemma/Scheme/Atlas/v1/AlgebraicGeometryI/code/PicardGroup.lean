module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Instance.v1.Atlas.AlgebraicGeometryI.code.PicardGroup
open TensorProduct InvertibleSheaves
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[dual_tensor_self_equiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
@[path]
private lemma main
  {R : Type u}
  [CommSemiring R]
  {M : Type*}
  [AddCommMonoid M]
  [Module R M]
  [Module.Invertible R M] :
-- imply
  Nonempty (Module.Dual R M ⊗[R] M ≃ₗ[R] R) :=
-- proof
  ⟨Module.Invertible.linearEquiv R M⟩


/--
[dual_tensor_self_equiv](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
public abbrev InvertibleSheaves.dual_tensor_self_equiv := @_root_.main



/--
[pic_mul_eq_tensor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
@[path]
private lemma pic_mul_eq_tensor_path
  {R : Type u}
  [CommSemiring R]
  [AddCommMonoid M]
  [Module R M]
  [Module.Invertible R M]
  [AddCommMonoid N]
  [Module R N]
  [Module.Invertible R N] :
-- imply
  CommRing.Pic.mk R (M ⊗[R] N) = CommRing.Pic.mk R M * CommRing.Pic.mk R N :=
-- proof
  CommRing.Pic.mk_tensor


/--
[pic_mul_eq_tensor](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
public abbrev InvertibleSheaves.pic_mul_eq_tensor := @_root_.pic_mul_eq_tensor_path



/--
[pic_identity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
@[path]
private lemma pic_identity_path
  {R : Type u}
  [CommSemiring R] :
-- imply
  CommRing.Pic.mk R R = 1 :=
-- proof
  CommRing.Pic.mk_self


/--
[pic_identity](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
public abbrev InvertibleSheaves.pic_identity := @_root_.pic_identity_path



/--
[pic_inv_eq_dual](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
@[path]
private lemma pic_inv_eq_dual_path
  {R : Type u}
  [CommSemiring R]
  [AddCommMonoid M]
  [Module R M]
  [Module.Invertible R M] :
-- imply
  CommRing.Pic.mk R (Module.Dual R M) = (CommRing.Pic.mk R M)⁻¹ :=
-- proof
  CommRing.Pic.mk_dual


/--
[pic_inv_eq_dual](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
public abbrev InvertibleSheaves.pic_inv_eq_dual := @_root_.pic_inv_eq_dual_path



/--
[pic_comm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
@[path]
private lemma pic_comm_path
  {R : Type u}
  [CommSemiring R]
  {a b : CommRing.Pic R} :
-- imply
  a * b = b * a :=
-- proof
  mul_comm a b


/--
[pic_comm](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
public abbrev InvertibleSheaves.pic_comm := @_root_.pic_comm_path



/--
[pic_eq_iff_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
@[path]
private lemma pic_eq_iff_iso_path
  {R : Type u}
  [CommSemiring R]
  [AddCommMonoid M]
  [Module R M]
  [Module.Invertible R M]
  [AddCommMonoid N]
  [Module R N]
  [Module.Invertible R N] :
-- imply
  CommRing.Pic.mk R M = CommRing.Pic.mk R N ↔ Nonempty (M ≃ₗ[R] N) :=
-- proof
  CommRing.Pic.mk_eq_mk_iff


/--
[pic_eq_iff_iso](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
public abbrev InvertibleSheaves.pic_eq_iff_iso := @_root_.pic_eq_iff_iso_path



/--
[pic_trivial_iff_free](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/PicardGroup.lean)
-/
@[path]
private lemma pic_trivial_iff_free_path
  {R : Type u}
  [CommSemiring R]
  [AddCommMonoid M]
  [Module R M]
  [Module.Invertible R M] :
-- imply
  CommRing.Pic.mk R M = 1 ↔ Module.Free R M :=
-- proof
  CommRing.Pic.mk_eq_one_iff_free


-- created on 2026-10-23
-- updated on 2026-12-30