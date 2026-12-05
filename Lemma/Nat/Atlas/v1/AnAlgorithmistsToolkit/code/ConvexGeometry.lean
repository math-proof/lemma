module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.ConvexGeometry.Part2
open Set ConvexGeometry
open scoped Pointwise
open MeasureTheory


/--
[IsConvexBody.convex](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/ConvexGeometry.lean)
-/
@[path]
private lemma main
  [TopologicalSpace E]
  [AddCommGroup E]
  [Module ℝ E]
  {C : Set E}
-- given
  (h : IsConvexBody C) :
-- imply
  Convex ℝ C :=
-- proof
  h.1

/--
[IsConvexBody.isCompact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/ConvexGeometry.lean)
-/
@[path]
private lemma is_compact_aux
  [TopologicalSpace E]
  [AddCommGroup E]
  [Module ℝ E]
  {C : Set E}
-- given
  (h : IsConvexBody C) :
-- imply
  IsCompact C :=
-- proof
  h.2.1

/--
[IsConvexBody.interior_nonempty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/ConvexGeometry.lean)
-/
@[path]
private lemma interior_nonempty_aux
  [TopologicalSpace E]
  [AddCommGroup E]
  [Module ℝ E]
  {C : Set E}
-- given
  (h : IsConvexBody C) :
-- imply
  (interior C).Nonempty :=
-- proof
  h.2.2

/--
[separating_hyperplane](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/ConvexGeometry.lean)
-/
@[path]
private lemma separating_hyperplane_aux
  [TopologicalSpace E]
  [AddCommGroup E]
  [Module ℝ E]
  [T2Space E]
  [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E]
  [LocallyConvexSpace ℝ E]
  {K : Set E}
  {p : E}
-- given
  (hK : IsConvexBody K)
  (hp : p ∉ K) :
-- imply
  ∃ (f : E →L[ℝ] ℝ) (u : ℝ), (∀ a ∈ K, f a < u) ∧ u < f p := by
-- proof
  have hclosed : IsClosed K := hK.2.1.isClosed
  obtain ⟨f, u, hlt, hgt⟩ := geometric_hahn_banach_closed_point hK.1 hclosed hp
  exact ⟨f, u, hlt, hgt⟩


-- created on 2026-10-23
-- updated on 2026-12-05
