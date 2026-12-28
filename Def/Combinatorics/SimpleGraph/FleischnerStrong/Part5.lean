module
import all Def.Combinatorics.SimpleGraph.Square
import all Def.Combinatorics.SimpleGraph.FleischnerStrong
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part3
public import Def.Combinatorics.SimpleGraph.StrongSquareCycle
public import Lemma.SimpleGraph.StrongSquareCycle
public import Lemma.SimpleGraph.VertexConnectivity
public import Theorem.SimpleGraph.Contraction
public import Theorem.SimpleGraph.EdgeIndexedMultigraph
public import Theorem.SimpleGraph.Riha
public import Theorem.Combinatorics.SimpleGraph.VertexConnectivity
public import Theorem.Combinatorics.SimpleGraph.Contraction.Part3
public import Def.Combinatorics.SimpleGraph.EdgeIndexedMultigraph.Part4
public import Def.Combinatorics.SimpleGraph.Riha
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Data.List.ChainOfFn
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.ZMod.Basic
public import Theorem.Combinatorics.SimpleGraph.FleischnerStrong


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/FleischnerStrong.lean -/
/-
Authors: Adam Kiezun, Muse Spark 1.3, Codex
-/
/-!
# The strengthened Fleischner theorem

This file proves the vertex-rooted form of Fleischner's theorem: the square has a Hamiltonian
cycle whose two edges at a prescribed vertex are edges of the original graph.

The proof-specific component, trail, transition, Euler-circuit, and marking constructions are
private to this module.
-/
/-! ## CycleComplement -/
namespace SimpleGraph

namespace Walk
variable {V : Type*} {G : SimpleGraph V} {x : V}

attribute [instance] ComponentTrailCover.edge_finite

noncomputable def BadCycleIncidence.attachment [DecidableEq V]
    {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
    {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
    (hp : p.IsHamiltonianCycle)
    (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
    (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
    (i : BadCycleIncidence p) : V :=
  Classical.choose (show ∃ v ∈ c.support, G.Adj i.vertex v from by
    obtain ⟨w, heq⟩ := Sym2.mem_iff_exists.mp i.mem_edge
    have he : s(some i.vertex, w) ∈ p.edges := by
      rw [← heq]
      apply p.mem_edges_toSubgraph.mp
      rw [← Subgraph.edgeSet_spanningCoe]
      exact i.edge.property
    have hnone : (G.contractOutside (c.componentVertices D)).Adj (some i.vertex) none := by
      cases w with
      | none =>
        have hv : some i.vertex ∈ p.toSubgraph.neighborSet none :=
          (Walk.adj_toSubgraph_iff_mem_edges.mpr he).symm
        rw [hp.1.neighborSet_toSubgraph_endpoint] at hv
        rcases hv with h | h
        · rw [h]; exact hfirst.symm
        · rw [h]; exact hlast
      | some e =>
        have hs : (G.contractOutside (c.componentVertices D)).square.Adj (some i.vertex) (some e) :=
          (G.contractOutside _).square.mem_edgeSet.mp (p.edges_subset_edgeSet he)
        have hnot : ¬G.square.Adj i.vertex e :=
          fun h => i.not_good ⟨i.vertex, e, heq, h⟩
        have hne : (i.vertex : V) ≠ e := fun h => hs.1 (congrArg some (Subtype.ext h))
        rcases hs.2 with h | ⟨u, hu, hv⟩
        · exact (hnot ⟨hne, Or.inl ((contractOutside_adj_some G _ _ _).mp h)⟩).elim
        cases u with
        | none => exact hu
        | some u =>
          exact (hnot ⟨hne, Or.inr ⟨u, (contractOutside_adj_some G _ _ _).mp hu,
            (contractOutside_adj_some G _ _ _).mp hv⟩⟩).elim
    obtain ⟨v, hv, ha⟩ := contractOutside_adj_none.mp hnone
    refine ⟨v, ?_, ha⟩
    by_contra h
    obtain ⟨u, hu, he⟩ := i.vertex.property
    apply hv
    refine ⟨⟨v, h⟩, D.mem_supp_of_adj_mem_supp hu ?_, rfl⟩
    change G.Adj u.val v
    rw [he]
    exact ha)

@[expose]
noncomputable def nontrivialCoverEnds [DecidableEq V]
    {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
    {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
    (hp : p.IsHamiltonianCycle)
    (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
    (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none) :
    NontrivialCoverEdge p → Sym2 V
  | Sum.inl e => s(goodCycleCoverLeft e, goodCycleCoverRight e)
  | Sum.inr i => s(i.vertex, i.attachment D hp hfirst hlast)

end Walk
end SimpleGraph
