module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[closedSubset_compactSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ProperClosedImage.lean)
-/
@[path]
private lemma main
  [TopologicalSpace X]
  [TopologicalSpace Y]
  [CompactSpace X]
  {Z : Set X}
-- given
  (hZ : IsClosed Z) :
-- imply
  CompactSpace Z :=
-- proof
  isCompact_iff_compactSpace.mp hZ.isCompact


/--
[closedSubset_compactSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ProperClosedImage.lean)
-/
public abbrev closedSubset_compactSpace := @_root_.main

/--
[isClosed_image_of_complete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ProperClosedImage.lean)
-/
@[path]
private lemma isClosed_image_of_complete_path
  [TopologicalSpace X]
  [TopologicalSpace Y]
  [CompactSpace X]
  [T2Space Y]
  {f : X → Y}
  {Z : Set X}
-- given
  (hf : Continuous f)
  (hZ : IsClosed Z) :
-- imply
  IsClosed (f '' Z) :=
-- proof
  hf.isProperMap.isClosedMap Z hZ


/--
[isClosed_image_of_complete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ProperClosedImage.lean)
-/
public abbrev isClosed_image_of_complete := @_root_.isClosed_image_of_complete_path

/--
[isClosed_range_of_complete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ProperClosedImage.lean)
-/
@[path]
private lemma isClosed_range_of_complete_path
  [TopologicalSpace X]
  [TopologicalSpace Y]
  [CompactSpace X]
  [T2Space Y]
  {f : X → Y}
-- given
  (hf : Continuous f) :
-- imply
  IsClosed (Set.range f) := by
-- proof
  rw [← Set.image_univ]
  exact isClosed_image_of_complete_path hf isClosed_univ


/--
[isClosed_range_of_complete](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ProperClosedImage.lean)
-/
public abbrev isClosed_range_of_complete := @_root_.isClosed_range_of_complete_path

/--
[prod_compactSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/Lec7ProperClosedImage.lean)
-/
@[path]
private lemma prod_compactSpace_path
  [TopologicalSpace X]
  [TopologicalSpace Y]
  [CompactSpace X]
  [CompactSpace Y] :
-- imply
  CompactSpace (X × Y) :=
-- proof
  inferInstance


-- created on 2026-10-23
-- updated on 2026-12-30