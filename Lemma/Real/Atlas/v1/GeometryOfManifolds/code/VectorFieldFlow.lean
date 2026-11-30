module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Structure.v1.Atlas.GeometryOfManifolds.code.VectorFieldFlow
open Manifold Topology Metric Set
public section


@[path]
private lemma main
  {n : ℕ}
  [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ⊤ M]
  {φ : SmoothFlow n M}
  {x : M} :
-- imply
  φ.toFun 0 x = x := by
-- proof
  apply φ.map_zero x


-- created on 2026-10-23
-- updated on 2026-11-29
