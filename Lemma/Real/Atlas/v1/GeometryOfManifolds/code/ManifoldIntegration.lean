module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Class.v1.Atlas.GeometryOfManifolds.code.ManifoldIntegration
open DifferentialFormSpace
open scoped Manifold ContDiff
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[IsCompactOrientedManifold.compactSpace](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ManifoldIntegration.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup E]
  [NormedSpace ℝ E]
  [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M]
  [ChartedSpace H M]
  [IsManifold I ∞ M]
-- given
  (h : IsCompactOrientedManifold I M) :
-- imply
  CompactSpace M :=
-- proof
  h.compact
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [IsCompactOrientedManifold I M]


-- created on 2026-10-23
-- updated on 2026-12-30