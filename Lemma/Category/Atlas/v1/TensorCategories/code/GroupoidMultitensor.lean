module
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.TensorCategories.code.GroupoidMultitensor
open CategoryTheory GroupoidMultitensor


/--
[FiniteGroupoidData.id_injective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GroupoidMultitensor.lean)
-/
@[path]
private lemma main
  {G : FiniteGroupoidData} :
-- imply
  Function.Injective G.id := by
-- proof
  intro x y h
  have hx := G.src_id x
  have hy := G.src_id y
  rw [h] at hx
  rw [← hx, hy]

/--
[FiniteGroupoidData.unitComponents_card](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GroupoidMultitensor.lean)
-/
@[path]
private lemma unitComponents_card
  {G : FiniteGroupoidData} :
-- imply
  G.unitComponents.card = Fintype.card G.Obj := by
-- proof
  simp [FiniteGroupoidData.unitComponents, Finset.card_image_of_injective _ (main (G := G))]

/--
[FiniteGroupoidData.finrank_endUnit](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GroupoidMultitensor.lean)
-/
@[path]
private lemma finrank_endUnit
  {k : Type w} [Field k]
  {G : FiniteGroupoidData} :
-- imply
  Module.finrank k (G.EndUnit k) = Fintype.card G.Obj :=
-- proof
  Module.finrank_pi k

/--
[FiniteGroupoidData.endUnit_iso_k_iff_singleObject](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GroupoidMultitensor.lean)
-/
@[path]
private lemma endUnit_iso_k_iff_singleObject
  {k : Type w} [Field k]
  {G : FiniteGroupoidData} :
-- imply
  Module.finrank k (G.EndUnit k) = 1 ↔ G.IsSingleObject := by
-- proof
  unfold FiniteGroupoidData.IsSingleObject
  rw [finrank_endUnit (G := G)]

/--
[FiniteGroupoidData.endUnit_dim_gt_one_of_multipleObjects](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TensorCategories/code/GroupoidMultitensor.lean)
-/
@[path]
private lemma endUnit_dim_gt_one_of_multipleObjects
  {k : Type w} [Field k]
  {G : FiniteGroupoidData}
-- given
  (h : Fintype.card G.Obj > 1) :
-- imply
  Module.finrank k (G.EndUnit k) > 1 := by
-- proof
  simpa only [finrank_endUnit (G := G)] using h


-- created on 2026-10-23
-- updated on 2026-12-13
