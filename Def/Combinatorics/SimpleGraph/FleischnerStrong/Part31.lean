module
import all Def.Combinatorics.SimpleGraph.EdgeIndexedMultigraph.Part2
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part8
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part15
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part20
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part21
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part22
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part23
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part27
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part28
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
public import Theorem.Combinatorics.SimpleGraph.FleischnerStrong.Part18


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

noncomputable def cutSplitCompressedCoverHom (c : G.Walk x x)
    (hc : c.IsCycle)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    [NeZero c.length] {d : Fin c.length → ℕ} (q : CyclicParityCompletion d)
    (cut : ActiveCycleCopy q) (hlast : q.copies (cycleLastIndex c.length) = 0)
    (D : c.outsideGraph.ConnectedComponent) :
    (cover D).multigraph.underlying →g
      (c.cutSplitCompressedMultigraph hc cover q cut hlast).underlying where
  toFun := id
  map_rel' := by
    intro u v huv
    obtain ⟨e, he⟩ := (cover D).multigraph.underlying_adj.mp huv
    let edge := c.cutCoverEdge cover q cut D e
    apply (c.cutSplitCompressedMultigraph hc cover q cut hlast).underlying_adj.mpr
    refine ⟨Sum.inl ⟨edge, ?_⟩, ?_⟩
    · rintro ⟨⟨i, side⟩, hi⟩
      have hval := congrArg Subtype.val hi
      have hside : side = 0 ∨ side = 1 := by
        have hsval : side.val = 0 ∨ side.val = 1 := by omega
        exact hsval.imp Fin.ext Fin.ext
      rcases hside with rfl | rfl <;> by_cases h : i.1.1.val < cut.1.val <;>
        simp [edge, EdgeIndexedMultigraph.transitionEdge, cutSplitCycleTransition,
          EdgeIndexedMultigraph.ParallelPair.liftTransition, splitCycleTransition, h,
          cutCoverEdge, augmentedCoverEdge, augmentedOriginalEdge, augmentedCopiedEdge] at hval
    · exact he

end Walk

end SimpleGraph

namespace SimpleGraph

namespace Walk
variable {V : Type*} {G : SimpleGraph V} {x : V}

end Walk

end SimpleGraph

namespace SimpleGraph

namespace EdgeIndexedMultigraph

/-- The next position in a nonempty finite cyclic order. -/
def cyclicNext (n : ℕ) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- The previous position in a nonempty finite cyclic order. -/
def cyclicPrev (n : ℕ) (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩

end EdgeIndexedMultigraph
end SimpleGraph
