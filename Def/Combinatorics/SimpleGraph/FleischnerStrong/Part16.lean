module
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
public import Instance.Finite.CompressedTransitionEdge
public import Instance.Finite.UnpairedTransitionEdge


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

namespace EdgeIndexedMultigraph

variable {V E : Type*} (M : EdgeIndexedMultigraph V E)

/-- Simultaneously compress a family of forced transitions. -/
@[expose]
def compressTransitions {T : Type*} (transition : T → M.EdgeTransition) :
    EdgeIndexedMultigraph V (M.CompressedTransitionEdge transition) where
  ends
    | Sum.inl e => M.ends e.1
    | Sum.inr t => s((transition t).before, (transition t).after)
  loopless := by
    intro e v he
    cases e with
    | inl e => exact M.loopless e.1 v he
    | inr t =>
        rcases Sym2.eq_iff.mp he with h | h
        · exact (transition t).before_ne_after (h.1.trans h.2.symm)
        · exact (transition t).before_ne_after (h.1.trans h.2.symm)

noncomputable def edgePartitionEquiv {T : Type*}
    (transition : T → M.EdgeTransition)
    (hinj : Function.Injective (M.transitionEdge transition)) :
    E ≃ M.UnpairedTransitionEdge transition ⊕ (T × Fin 2) := by
  classical
  exact
    (Equiv.sumCompl (fun e ↦ e ∈ Set.range (M.transitionEdge transition))).symm |>.trans
      (Equiv.sumCongr (Equiv.ofInjective _ hinj).symm (Equiv.refl _)) |>.trans
      (Equiv.sumComm _ _)

noncomputable def incidenceWeight (v : V) (e : E) : ZMod 2 := by
  classical
  exact if M.Inc v e then 1 else 0

/-- The original edge identities represented by one compressed edge. -/
@[expose]
def transitionExpansionEdges {T : Type*}
    (transition : T → M.EdgeTransition) :
    M.CompressedTransitionEdge transition → List E
  | Sum.inl e => [e.1]
  | Sum.inr t => [(transition t).left, (transition t).right]

/-- Two edge identities occur consecutively, in either order, in an edge list. -/
def EdgesAdjacent (a b : E) (l : List E) : Prop :=
  ∃ before after, l = before ++ a :: b :: after ∨
    l = before ++ b :: a :: after

end EdgeIndexedMultigraph
end SimpleGraph
