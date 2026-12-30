module
import all Def.Combinatorics.SimpleGraph.EdgeIndexedMultigraph.Part2
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part8
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part15
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part20
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part21
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part22
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part23
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part25
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part27
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part29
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
public import Theorem.Combinatorics.SimpleGraph.FleischnerStrong.Part17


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

noncomputable def splitCompressedCoverHom (c : G.Walk x x) (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (k : Fin c.length) (hlast : q.copies (cycleLastIndex c.length) = 0)
    (D : c.outsideGraph.ConnectedComponent) :
    (cover D).multigraph.underlying →g
      (c.splitCompressedMultigraph hc cover q k hlast).underlying where
  toFun := id
  map_rel' := by
    intro u v huv
    obtain ⟨e, he⟩ := (cover D).multigraph.underlying_adj.mp huv
    apply (c.splitCompressedMultigraph hc cover q k hlast).underlying_adj.mpr
    refine ⟨Sum.inl ⟨c.augmentedCoverEdge cover q D e, ?_⟩, ?_⟩
    · rintro ⟨⟨i, side⟩, hi⟩
      have hside : side = 0 ∨ side = 1 := by
        have hval : side.val = 0 ∨ side.val = 1 := by omega
        exact hval.imp Fin.ext Fin.ext
      rcases hside with rfl | rfl <;> by_cases h : i.1.val < k.val <;>
        simp [EdgeIndexedMultigraph.transitionEdge, splitCycleTransition, h,
          augmentedCoverEdge, augmentedOriginalEdge, augmentedCopiedEdge] at hi
    · exact he

noncomputable def forwardLastCompressedCoverHom (c : G.Walk x x)
    (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (hlast : q.copies (cycleLastIndex c.length) = 1)
    (D : c.outsideGraph.ConnectedComponent) :
    (cover D).multigraph.underlying →g
      (c.forwardLastCutCompressedMultigraph hc cover q hlast).underlying where
  toFun := id
  map_rel' := by
    intro u v huv
    obtain ⟨e, he⟩ := (cover D).multigraph.underlying_adj.mp huv
    let cut := lastActiveCycleCopy q hlast
    let edge := c.cutCoverEdge cover q cut D e
    apply (c.forwardLastCutCompressedMultigraph hc cover q hlast).underlying_adj.mpr
    refine ⟨Sum.inl ⟨edge, ?_⟩, ?_⟩
    · rintro ⟨⟨i, side⟩, hi⟩
      have hval := congrArg Subtype.val hi
      have hside : side = 0 ∨ side = 1 := by
        have hsval : side.val = 0 ∨ side.val = 1 := by omega
        exact hsval.imp Fin.ext Fin.ext
      rcases hside with rfl | rfl
      · have hcycle : c.augmentedCoverEdge cover q D e =
            c.augmentedOriginalEdge cover q (i.1.1 - 1) := by
          simpa [edge, EdgeIndexedMultigraph.transitionEdge,
            forwardLastCutCycleTransition, cutCoverEdge, cutOriginalEdge] using hval.symm
        simp [augmentedCoverEdge, augmentedOriginalEdge] at hcycle
      · have hcycle : c.augmentedCoverEdge cover q D e =
            c.augmentedCopiedEdge cover q i.1.2 := by
          simpa [edge, EdgeIndexedMultigraph.transitionEdge,
            forwardLastCutCycleTransition, cutCoverEdge, cutCopiedEdge] using hval.symm
        simp [augmentedCoverEdge, augmentedCopiedEdge] at hcycle
    · exact he

end Walk
end SimpleGraph
