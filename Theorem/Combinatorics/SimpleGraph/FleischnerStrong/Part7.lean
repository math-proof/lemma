module
import all Theorem.Combinatorics.SimpleGraph.FleischnerStrong.Part4
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part12
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part8
import all Def.Combinatorics.SimpleGraph.EdgeIndexedMultigraph.Part2
import all Def.Combinatorics.SimpleGraph.Riha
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
public import Def.Combinatorics.SimpleGraph.FleischnerStrong.Part12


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

private theorem IsCycle.sub_one_ne {c : G.Walk x x} (hc : c.IsCycle)
  [NeZero c.length] (i : Fin c.length) : i - 1 ≠ i := by
  intro hi
  have hadd := congrArg (fun z : Fin c.length ↦ z + 1) hi
  rw [sub_add_cancel] at hadd
  have hzero : (0 : Fin c.length) = 1 := by
    apply add_left_cancel (a := i)
    simpa using hadd
  have hlength : 1 < c.length := lt_of_lt_of_le (by omega) hc.three_le_length
  have hval := congrArg (fun z : Fin c.length ↦ z.val) hzero
  simp at hval
  omega

private theorem IsCycle.getVert_injective_fin {c : G.Walk x x} (hc : c.IsCycle) :
    Function.Injective (fun i : Fin c.length ↦ c.getVert i) := by
  intro i j hij
  exact Fin.ext (hc.getVert_injOn' (show i.val ≤ c.length - 1 by omega)
    (show j.val ≤ c.length - 1 by omega) hij)

private theorem IsCycle.getVert_succ_eq_add_one {c : G.Walk x x} (hc : c.IsCycle)
    [NeZero c.length] (i : Fin c.length) :
    c.getVert (i.val + 1) = c.getVert (i + 1 : Fin c.length) := by
  have hlength : 1 < c.length := lt_of_lt_of_le (by omega) hc.three_le_length
  have hone : (1 : Fin c.length).val = 1 := Nat.mod_eq_of_lt hlength
  by_cases hlt : i.val + 1 < c.length
  · have hval : (i + 1 : Fin c.length).val = i.val + 1 := by
      have haddlt : i.val + (1 : Fin c.length).val < c.length := by
        rw [hone]
        exact hlt
      rw [Fin.val_add_eq_of_add_lt haddlt, hone]
    rw [hval]
  · have heq : i.val + 1 = c.length := by omega
    have hzero : (i + 1 : Fin c.length) = 0 := by
      apply Fin.ext
      simp [Fin.val_add, heq]
    rw [heq, c.getVert_length, hzero]
    change x = c.getVert 0
    exact c.getVert_zero.symm

theorem cycleCopyMultigraph_inc_getVert_iff {c : G.Walk x x}
    (hc : c.IsCycle) [NeZero c.length] {d : Fin c.length → ℕ}
    (q : CyclicParityCompletion d) (i : Fin c.length) (e : c.CycleCopyEdge q) :
    (c.cycleCopyMultigraph q).Inc (c.getVert i) e ↔
      e.1 = i ∨ e.1 = i - 1 := by
  change c.getVert i ∈ s(c.getVert e.1, c.getVert (e.1.val + 1)) ↔ _
  rw [hc.getVert_succ_eq_add_one]
  constructor
  · intro he
    rcases Sym2.mem_iff.mp he with he | he
    · exact Or.inl (hc.getVert_injective_fin he.symm)
    · have hi : i = e.1 + 1 := hc.getVert_injective_fin he
      exact Or.inr (eq_sub_iff_add_eq.mpr hi.symm)
  · rintro (rfl | he)
    · exact Sym2.mem_iff.mpr (Or.inl rfl)
    · apply Sym2.mem_iff.mpr
      right
      apply congrArg c.getVert
      rw [he, sub_add_cancel]

theorem no_cover_inc_bound_vertex [Finite V] (c : G.Walk x x)
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D)
    (i : Fin c.length) (hbound : c.IsBoundVertex (c.getVert i))
    (D : c.outsideGraph.ConnectedComponent) (f : (cover D).Edge) :
    ¬(c.trailSystemMultigraph cover).Inc (c.getVert i) (Sum.inr ⟨D, f⟩) := by
  intro hinc
  obtain ⟨z, hzD, hzinc⟩ := (cover D).meets_component f
  have hzout : z ∉ c.support := c.componentVertices_subset_compl D hzD
  have hne : c.getVert i ≠ z := by
    intro h
    exact hzout (h ▸ c.getVert_mem_support i)
  change c.getVert i ∈ (cover D).multigraph.ends f at hinc
  have hends : (cover D).multigraph.ends f = s(c.getVert i, z) :=
    (Sym2.mem_and_mem_iff hne).mp ⟨hinc, hzinc⟩
  have hadj : G.Adj (c.getVert i) z :=
    (cover D).cycle_edge f _ _ hends (Or.inl (c.getVert_mem_support i))
  exact hzout (hbound.2 hadj)

end Walk
end SimpleGraph
