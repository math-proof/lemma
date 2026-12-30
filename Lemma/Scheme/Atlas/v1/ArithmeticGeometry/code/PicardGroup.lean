module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.ArithmeticGeometry.code.PicardGroup
open Theorem19_14
open CurveWithOrd CurveWithConstants
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[exact_at_functionField_mathlib](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PicardGroup.lean)
-/
@[path]
private lemma main
  {C : Type*}
  {k : Type*}
  {F : Type*}
  [Field k]
  [Field F] :
-- imply
  Function.Exact (constantsEmb (k := k) (F := F)) (divMap C k F) := by
-- proof
  intro f
  exact CurveWithConstants.exact_at_functionField (C := C) (k := k) f


/--
[exact_at_functionField_mathlib](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PicardGroup.lean)
-/
public abbrev Theorem19_14.exact_at_functionField_mathlib := @_root_.main


/--
[exact_at_DivGroup_mathlib](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PicardGroup.lean)
-/
@[path]
private lemma exact_at_DivGroup_mathlib_path
  {C : Type*}
  {k : Type*}
  {F : Type*}
  [Field k]
  [Field F] :
-- imply
  Function.Exact (divMap C k F) (toPicMap C k F) := by
-- proof
  intro D
  constructor
  · intro hD
    have hD' : D ∈ (toPicMap C k F).ker := AddMonoidHom.mem_ker.mpr hD
    rw [toPicMap, QuotientAddGroup.ker_mk'] at hD'
    obtain ⟨f, hf⟩ := hD'
    exact ⟨f, hf⟩
  · rintro ⟨f, rfl⟩
    show toPicMap C k F (principalDivisor f) = 0
    have : principalDivisor f ∈ principalDivisors (C := C) (F := F) := ⟨f, rfl⟩
    have hker : principalDivisor f ∈ (toPicMap C k F).ker := by
      rwa [toPicMap, QuotientAddGroup.ker_mk']
    exact AddMonoidHom.mem_ker.mp hker


/--
[exact_at_DivGroup_mathlib](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PicardGroup.lean)
-/
public abbrev Theorem19_14.exact_at_DivGroup_mathlib := @_root_.exact_at_DivGroup_mathlib_path


/--
[toPicMap_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PicardGroup.lean)
-/
@[path]
private lemma toPicMap_surjective_path
  {C : Type*}
  {k : Type*}
  {F : Type*}
  [Field k]
  [Field F] :
-- imply
  Function.Surjective (toPicMap C k F) :=
-- proof
  QuotientAddGroup.mk'_surjective principalDivisors


/--
[toPicMap_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PicardGroup.lean)
-/
public abbrev Theorem19_14.toPicMap_surjective := @_root_.toPicMap_surjective_path


/--
[picard_exact_sequence](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ArithmeticGeometry/code/PicardGroup.lean)
-/
@[path]
private lemma picard_exact_sequence_path
  {C : Type*}
  {k : Type*}
  {F : Type*}
  [Field k]
  [Field F] :
-- imply
  Function.Injective (constantsEmb (k := k) (F := F)) ∧ Function.Exact (constantsEmb (k := k) (F := F)) (divMap C k F) ∧ Function.Exact (divMap C k F) (toPicMap C k F) ∧ Function.Surjective (toPicMap C k F) :=
-- proof
  ⟨CurveWithConstants.constantsEmb_injective,
    main C k F,
    exact_at_DivGroup_mathlib_path C k F,
    toPicMap_surjective_path C k F⟩


-- created on 2026-10-23
-- updated on 2026-12-30