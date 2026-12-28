module
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part4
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
public import Def.Combinatorics.SimpleGraph.FleischnerStrong.Part4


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

variable {V : Type*} {G : SimpleGraph V}

attribute [instance] ComponentTrailCover.edge_finite

theorem goodCycleCoverEdge_eq {S : Set V}
    {p : (G.contractOutside S).square.Walk none none}
    (e : {e : CycleCoverEdge p // IsGoodCycleCoverEdge e}) :
    (e.1 : Sym2 (Option S)) =
      s(some (goodCycleCoverLeft e), some (goodCycleCoverRight e)) :=
  e.property.choose_spec.choose_spec.1

theorem goodCycleCoverEdge_adj {S : Set V}
    {p : (G.contractOutside S).square.Walk none none}
    (e : {e : CycleCoverEdge p // IsGoodCycleCoverEdge e}) :
    G.square.Adj (goodCycleCoverLeft e) (goodCycleCoverRight e) :=
  e.property.choose_spec.choose_spec.2

end Walk
end SimpleGraph
