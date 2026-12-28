/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/EdgeIndexedMultigraph.lean -/

/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/

module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Def.Combinatorics.SimpleGraph.EdgeIndexedMultigraph.Part3
@[expose] public section


namespace SimpleGraph.EdgeIndexedMultigraph

variable {V E : Type*} (M : EdgeIndexedMultigraph V E)
/-- An incidence trail collapsed to an indexed walk, with its edge-list identity. -/
structure IncidenceCollapse [DecidableEq V] {u v : V}
    (p : M.incidenceGraph.Walk (Sum.inl u) (Sum.inl v)) where
  walk : M.IndexedWalk u v
  edges_eq : walk.edges = edgeProjection p.support

end SimpleGraph.EdgeIndexedMultigraph
