module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AlgebraicGeometryI.code.SerreDualityLinear.Part4
open SerreDualityP1
open CohomologyP1
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[residueShift_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma main
-- imply
  Function.Involutive residueShift := by
-- proof
  intro i; simp [residueShift]


/--
[residueShift_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev SerreDualityP1.residueShift_involutive := @_root_.main


/--
[residueShift_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma residueShift_injective_path
-- imply
  Function.Injective residueShift :=
-- proof
  residueShift_involutive.injective


/--
[residueShift_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev SerreDualityP1.residueShift_injective := @_root_.residueShift_injective_path


/--
[serre_duality_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma serre_duality_finrank_path
  {k : Type}
  [Field k]
  {n : ℤ}
-- given
  (hn : n < -1) :
-- imply
  Module.finrank k ((ℤ →₀ k) ⧸ (NonNeg k ⊔ AtMost k n)) = Module.finrank k ↥(CechH0 k (-2 - n)) :=
-- proof
  (serre_duality_P1 k n hn).finrank_eq


/--
[serre_duality_finrank](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev SerreDualityP1.serre_duality_finrank := @_root_.serre_duality_finrank_path


/--
[residueShift_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma residueShift_zero_path
-- imply
  residueShift 0 = -1 := by
-- proof
simp [residueShift]


/--
[residueShift_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev SerreDualityP1.residueShift_zero := @_root_.residueShift_zero_path


/--
[residueShift_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma residueShift_neg_one_path
-- imply
  residueShift (-1) = 0 := by
-- proof
simp [residueShift]


/--
[residueShift_neg_one](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev SerreDualityP1.residueShift_neg_one := @_root_.residueShift_neg_one_path


/--
[residueShift_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma residueShift_add_path
  {i : ℤ} :
-- imply
  residueShift i + i = -1 := by
-- proof
  simp [residueShift]


/--
[residueShift_add](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev SerreDualityP1.residueShift_add := @_root_.residueShift_add_path


/--
[residueShift_antitone](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma residueShift_antitone_path
-- imply
  Antitone residueShift := by
-- proof
  intro a b hab; simp [residueShift]; omega


/--
[residueShift_antitone](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev SerreDualityP1.residueShift_antitone := @_root_.residueShift_antitone_path


/--
[residueShift_comp_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma residueShift_comp_self_eq_path :
-- imply
  residueShift ∘ residueShift = id := by
-- proof
  apply SerreDualityP1.residueShift_comp_self


/--
[residueShift_comp_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev residueShift_comp_self_eq := @_root_.residueShift_comp_self_eq_path

/--
[shiftMap_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma shiftMap_involutive_eq_path
  {k : Type*}
  [Field k] :
-- imply
  Function.Involutive (shiftMap k) := by
-- proof
  apply SerreDualityP1.shiftMap_involutive k


/--
[shiftMap_involutive](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev shiftMap_involutive_eq := @_root_.shiftMap_involutive_eq_path

/--
[shiftEquiv_coe_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma shiftEquiv_coe_eq_eq_path
  {k : Type*}
  [Field k] :
-- imply
  (shiftEquiv k : (ℤ →₀ k) →ₗ[k] (ℤ →₀ k)) = shiftMap k := by
-- proof
  apply SerreDualityP1.shiftEquiv_coe_eq k


/--
[shiftEquiv_coe_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev shiftEquiv_coe_eq_eq := @_root_.shiftEquiv_coe_eq_eq_path

/--
[residueShift_image_Ioo](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma residueShift_image_Ioo_eq_path
  {n : ℤ} :
-- imply
  residueShift '' (Set.Ioo n 0) = Set.Icc 0 (-2 - n) := by
-- proof
  apply SerreDualityP1.residueShift_image_Ioo n


/--
[residueShift_image_Ioo](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
public abbrev residueShift_image_Ioo_eq := @_root_.residueShift_image_Ioo_eq_path

/--
[shiftMap_supported_Ioo](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/SerreDualityLinear.lean)
-/
@[path]
private lemma shiftMap_supported_Ioo_eq_path
  {k : Type*}
  [Field k]
  {n : ℤ} :
-- imply
  Submodule.map (shiftMap k) (Finsupp.supported k k (Set.Ioo n 0)) = Finsupp.supported k k (Set.Icc 0 (-2 - n)) := by
-- proof
  apply SerreDualityP1.shiftMap_supported_Ioo k n


-- created on 2026-10-23
-- updated on 2026-12-30