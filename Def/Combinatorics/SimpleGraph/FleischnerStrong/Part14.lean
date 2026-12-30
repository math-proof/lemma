module
import all Def.Combinatorics.SimpleGraph.FleischnerStrong
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part8
import all Def.Combinatorics.SimpleGraph.EdgeIndexedMultigraph.Part2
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
public import Theorem.Combinatorics.SimpleGraph.FleischnerStrong.Part8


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

noncomputable def cycleCopyIncidenceEquiv {c : G.Walk x x}
    (hc : c.IsCycle) [NeZero c.length] {d : Fin c.length → ℕ}
    (q : CyclicParityCompletion d) (i : Fin c.length) :
    {e : c.CycleCopyEdge q // (c.cycleCopyMultigraph q).Inc (c.getVert i) e} ≃
      Fin (q.copies (i - 1)) ⊕ Fin (q.copies i) where
  toFun := cycleCopyIncidenceTo hc q i
  invFun := cycleCopyIncidenceFrom hc q i
  left_inv := cycleCopyIncidence_leftInverse hc q i
  right_inv := cycleCopyIncidence_rightInverse hc q i


/-- The canonical copy choices that correct the trail-system degrees on a cycle. -/
noncomputable def cycleEulerizationCompletion [Finite V]
    (c : G.Walk x x) (hc : c.IsCycle) [NeZero c.length]
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D) :
    CyclicParityCompletion
      (fun i : Fin c.length ↦ (c.trailSystemMultigraph cover).degree (c.getVert i)) :=
  cyclicParityCompletion _ <| by
    classical
    have happ (i : Fin c.length) : (hc.finLengthEquivSupport i).1 = c.getVert i := by
      simp [IsCycle.finLengthEquivSupport, c.getVert_eq_support_getElem i.isLt.le]
    have hdeg {v : V} (hv : v ∉ c.support) :
        (c.trailSystemMultigraph cover).degree v = 2 := by
      let D := outsideComponent c hv
      calc
        (c.trailSystemMultigraph cover).degree v =
          Nat.card {e : c.TrailSystemEdge cover |
            (c.trailSystemMultigraph cover).Inc v e} := by
          rw [EdgeIndexedMultigraph.degree, Nat.card_coe_set_eq]
        _ = Nat.card {e : (cover D).Edge | (cover D).multigraph.Inc v e} :=
          Nat.card_congr (trailSystemIncidenceEquiv c cover hv).symm
        _ = (cover D).multigraph.degree v := by
          rw [EdgeIndexedMultigraph.degree, Nat.card_coe_set_eq]
        _ = 2 := (cover D).degree_eq_two v ⟨⟨v, hv⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩
    let _ := Fintype.ofFinite V
    let M := c.trailSystemMultigraph cover
    have htotal : Even (∑ v : V, M.degree v) := M.even_sum_degree
    let cycleVertices : Finset V := Finset.univ.filter fun v ↦ v ∈ c.support
    let outsideVertices : Finset V := Finset.univ.filter fun v ↦ v ∉ c.support
    have hsplit : (∑ v ∈ cycleVertices, M.degree v) +
      (∑ v ∈ outsideVertices, M.degree v) = ∑ v : V, M.degree v := by
      simpa [cycleVertices, outsideVertices] using
        Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun v : V ↦ v ∈ c.support) (fun v ↦ M.degree v)
    rw [← hsplit] at htotal
    have hout : Even (∑ v ∈ outsideVertices, M.degree v) := by
      have heq : (∑ v ∈ outsideVertices, M.degree v) =
        ∑ _v ∈ outsideVertices, 2 := by
        apply Finset.sum_congr rfl
        intro v hv
        apply hdeg
        simpa [outsideVertices] using hv
      rw [heq]
      exact ⟨outsideVertices.card, by simp; omega⟩
    have hsupport : Even (∑ v ∈ cycleVertices, M.degree v) :=
      (Nat.even_add.mp htotal).mpr hout
    have hsum : (∑ i : Fin c.length, M.degree (c.getVert i)) =
      ∑ v ∈ cycleVertices, M.degree v := by
      refine Finset.sum_bij (s := (Finset.univ : Finset (Fin c.length)))
        (t := cycleVertices) (fun i _ ↦ c.getVert i) ?_ ?_ ?_ ?_
      · intro i _
        simp [cycleVertices]
      · intro i _ j _ hij
        apply hc.finLengthEquivSupport.injective
        apply Subtype.ext
        simpa only [happ] using hij
      · intro v hv
        have hvc : v ∈ c.support := by simpa [cycleVertices] using hv
        let v' : {z : V // z ∈ c.support} := ⟨v, hvc⟩
        let i := hc.finLengthEquivSupport.symm v'
        refine ⟨i, Finset.mem_univ _, ?_⟩
        apply (happ i).symm.trans
        simpa only [i, v'] using
          congrArg Subtype.val (hc.finLengthEquivSupport.apply_symm_apply v')
      · intro i _
        rfl
    rwa [hsum]

/-- The Step A trail system together with its parity-correcting cycle-edge copies. -/
noncomputable def cycleEulerizationMultigraph [Finite V]
    (c : G.Walk x x) (hc : c.IsCycle) [NeZero c.length]
    (cover : (D : c.outsideGraph.ConnectedComponent) → c.ComponentTrailCover D) :=
  (c.trailSystemMultigraph cover).disjointSum
    (c.cycleCopyMultigraph (c.cycleEulerizationCompletion hc cover))

end Walk
end SimpleGraph
