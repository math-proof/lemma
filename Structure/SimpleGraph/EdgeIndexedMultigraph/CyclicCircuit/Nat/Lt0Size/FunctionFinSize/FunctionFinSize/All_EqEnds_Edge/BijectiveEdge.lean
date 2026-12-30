/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/FleischnerStrong.lean -/

/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/

module
public import Def.Combinatorics.SimpleGraph.FleischnerStrong.Part31
@[expose] public section


namespace SimpleGraph.EdgeIndexedMultigraph

universe u v
variable {V : Type u} {E : Type v} (M : EdgeIndexedMultigraph V E)
/-- A finite directed traversal of every edge identity around one circuit. -/
structure CyclicCircuit where
  /-- Number of edge positions. -/
  size : ℕ
  size_pos : 0 < size
  /-- Vertex before the edge at a cyclic position. -/
  vertex : Fin size → V
  /-- Edge traversed from this position to the next one. -/
  edge : Fin size → E
  /-- The indexed edge has the displayed consecutive endpoints. -/
  ends_edge : ∀ i, M.ends (edge i) =
    s(vertex i, vertex (cyclicNext size size_pos i))
  /-- Every edge identity occurs exactly once. -/
  edge_bijective : Function.Bijective edge

end SimpleGraph.EdgeIndexedMultigraph
