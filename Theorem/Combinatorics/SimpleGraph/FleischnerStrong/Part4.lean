module
import all Def.Combinatorics.SimpleGraph.StrongSquareCycle
import all Def.Combinatorics.SimpleGraph.FleischnerStrong
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part5
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part6
import all Def.Combinatorics.SimpleGraph.FleischnerStrong.Part7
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
public import Def.Combinatorics.SimpleGraph.FleischnerStrong.Part7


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

theorem nontrivialCoverEnds_good_eq [DecidableEq V]
    {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
    {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
    (hp : p.IsHamiltonianCycle)
    (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
    (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
    (e : CycleCoverEdge p) (hgood : IsGoodCycleCoverEdge e)
    (a b : c.componentVertices D) (he : (e : Sym2 _) = s(some a, some b)) :
    nontrivialCoverEnds D hp hfirst hlast
      (Sum.inl (⟨e, hgood⟩ : {e : CycleCoverEdge p // IsGoodCycleCoverEdge e})) =
        s((a : V), (b : V)) := by
  let f : Option (c.componentVertices D) → V := fun z ↦ z.elim a Subtype.val
  have hpair := he.symm.trans (goodCycleCoverEdge_eq ⟨e, hgood⟩)
  have hmapped := congrArg (Sym2.map f) hpair
  simpa [nontrivialCoverEnds, f] using hmapped.symm

theorem IsGoodCycleCoverEdge.adj_of_eq {S : Set V}
    {p : (G.contractOutside S).square.Walk none none} (e : CycleCoverEdge p)
    (hgood : IsGoodCycleCoverEdge e) (a b : S)
    (he : (e : Sym2 (Option S)) = s(some a, some b)) : G.square.Adj a b := by
  let g : {e : CycleCoverEdge p // IsGoodCycleCoverEdge e} := ⟨e, hgood⟩
  let f : Option S → V := fun z ↦ z.elim a Subtype.val
  have hpair := he.symm.trans (goodCycleCoverEdge_eq g)
  have hmapped : s((a : V), (b : V)) =
      s((goodCycleCoverLeft g : V), (goodCycleCoverRight g : V)) := by
    simpa [f] using congrArg (Sym2.map f) hpair
  apply G.square.mem_edgeSet.mp
  rw [hmapped]
  exact G.square.mem_edgeSet.mpr (goodCycleCoverEdge_adj g)

private theorem componentVertices_subset_compl (c : G.Walk x x)
  (D : c.outsideGraph.ConnectedComponent) :
  c.componentVertices D ⊆ {v | v ∉ c.support} := by
  rintro v ⟨w, _, rfl⟩
  exact w.property

private theorem BadCycleIncidence.attachment_mem [DecidableEq V]
  {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
  {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
  (hp : p.IsHamiltonianCycle)
  (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
  (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
  (i : BadCycleIncidence p) : i.attachment D hp hfirst hlast ∈ c.support := by
    unfold BadCycleIncidence.attachment
    generalize_proofs h
    exact (Classical.choose_spec h).1

private theorem BadCycleIncidence.adj_attachment [DecidableEq V]
  {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
  {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
  (hp : p.IsHamiltonianCycle)
  (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
  (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
  (i : BadCycleIncidence p) : G.Adj i.vertex (i.attachment D hp hfirst hlast) := by
    unfold BadCycleIncidence.attachment
    generalize_proofs h
    exact (Classical.choose_spec h).2

private theorem IsGoodCycleCoverEdge.not_of_none_mem {S : Set V}
  {p : (G.contractOutside S).square.Walk none none} (e : CycleCoverEdge p)
  (hnone : none ∈ (e : Sym2 (Option S))) : ¬IsGoodCycleCoverEdge e := by
  rintro ⟨a, b, he, _⟩
  rw [he] at hnone
  simp at hnone

private theorem nontrivialCoverEnds_meets_component [DecidableEq V]
  {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
  {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
  (hp : p.IsHamiltonianCycle)
  (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
  (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
  (e : NontrivialCoverEdge p) :
  ∃ v ∈ c.componentVertices D,
    v ∈ nontrivialCoverEnds D hp hfirst hlast e := by
  cases e with
  | inl e =>
    exact ⟨goodCycleCoverLeft e, (goodCycleCoverLeft e).property,
      Sym2.mem_iff.mpr (Or.inl rfl)⟩
  | inr i =>
    exact ⟨i.vertex, i.vertex.property, Sym2.mem_iff.mpr (Or.inl rfl)⟩

private theorem nontrivialCoverEnds_endpoints_mem [DecidableEq V]
  {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
  {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
  (hp : p.IsHamiltonianCycle)
  (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
  (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
  (e : NontrivialCoverEdge p) (v : V)
  (hv : v ∈ nontrivialCoverEnds D hp hfirst hlast e) :
  v ∈ c.componentVertices D ∨ v ∈ c.support := by
  cases e with
  | inl e =>
    obtain hv | hv := Sym2.mem_iff.mp hv
    · exact Or.inl (hv.symm ▸ (goodCycleCoverLeft e).property)
    · exact Or.inl (hv.symm ▸ (goodCycleCoverRight e).property)
  | inr i =>
    obtain hv | hv := Sym2.mem_iff.mp hv
    · exact Or.inl (hv.symm ▸ i.vertex.property)
    · exact Or.inr (hv.symm ▸ i.attachment_mem D hp hfirst hlast)

private theorem nontrivialCoverEnds_cycle_edge [DecidableEq V]
    {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
    {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
    (hp : p.IsHamiltonianCycle)
    (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
    (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
    (e : NontrivialCoverEdge p) (u v : V)
    (he : nontrivialCoverEnds D hp hfirst hlast e = s(u, v))
    (hcycle : u ∈ c.support ∨ v ∈ c.support) : G.Adj u v := by
  cases e with
  | inl e =>
      exfalso
      rcases hcycle with hu | hv
      · have huEnds : u ∈ nontrivialCoverEnds D hp hfirst hlast (Sum.inl e) :=
          he.symm ▸ Sym2.mem_iff.mpr (Or.inl rfl)
        change u ∈ s((goodCycleCoverLeft e : V), (goodCycleCoverRight e : V)) at huEnds
        rcases Sym2.mem_iff.mp huEnds with hlu | hru
        · exact (c.componentVertices_subset_compl D (goodCycleCoverLeft e).property)
            (hlu ▸ hu)
        · exact (c.componentVertices_subset_compl D (goodCycleCoverRight e).property)
            (hru ▸ hu)
      · have hvEnds : v ∈ nontrivialCoverEnds D hp hfirst hlast (Sum.inl e) :=
          he.symm ▸ Sym2.mem_iff.mpr (Or.inr rfl)
        change v ∈ s((goodCycleCoverLeft e : V), (goodCycleCoverRight e : V)) at hvEnds
        rcases Sym2.mem_iff.mp hvEnds with hlv | hrv
        · exact (c.componentVertices_subset_compl D (goodCycleCoverLeft e).property)
            (hlv ▸ hv)
        · exact (c.componentVertices_subset_compl D (goodCycleCoverRight e).property)
            (hrv ▸ hv)
  | inr i =>
      have hi := i.adj_attachment D hp hfirst hlast
      apply G.mem_edgeSet.mp
      rw [← he]
      exact G.mem_edgeSet.mpr hi

private theorem nontrivialCoverEdgeFinite {S : Set V} [Finite S]
    {p : (G.contractOutside S).square.Walk none none} :
    Finite (NontrivialCoverEdge p) := by
  classical
  let _ := Fintype.ofFinite S
  let f : NontrivialCoverEdge p →
      Sym2 (Option S) ⊕ (Sym2 (Option S) × S)
    | Sum.inl e => Sum.inl e.1.1
    | Sum.inr i => Sum.inr (i.edge.1, i.vertex)
  apply Finite.of_injective f
  intro e e' he
  cases e with
  | inl e =>
      cases e' with
      | inl e' =>
          apply congrArg Sum.inl
          apply Subtype.ext
          apply Subtype.ext
          exact Sum.inl.inj he
      | inr i => contradiction
  | inr i =>
      cases e' with
      | inl e' => contradiction
      | inr i' =>
          cases i with
          | mk ie iv im ib =>
              cases i' with
              | mk je jv jm jb =>
                  have hi : (ie.1, iv) = (je.1, jv) := Sum.inr.inj he
                  have hie : ie = je := Subtype.ext (congrArg Prod.fst hi)
                  subst je
                  have hiv : iv = jv := congrArg Prod.snd hi
                  subst jv
                  rfl

private theorem nontrivialCoverMultigraph_degree_eq_two [Finite V]
  [DecidableEq V] {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
  {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
  (hp : p.IsHamiltonianCycle)
  (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
  (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
  (d : c.componentVertices D) :
  (nontrivialCoverMultigraph D hp hfirst hlast).degree d = 2 := by
  classical
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (Option (c.componentVertices D))
  let H := p.toSubgraph.spanningCoe
  have hsubdegree : p.toSubgraph.degree (some d) = 2 := by
    rw [Subgraph.degree, Set.fintypeCard_eq_ncard]
    exact hp.1.ncard_neighborSet_toSubgraph_eq_two (hp.mem_support (some d))
  have hincidence : Nat.card (H.incidenceSet (some d)) = 2 := by
    rw [Nat.card_eq_fintype_card, H.card_incidenceSet_eq_degree]
    change p.toSubgraph.spanningCoe.degree (some d) = 2
    rwa [Subgraph.degree_spanningCoe]
  rw [EdgeIndexedMultigraph.degree, ← Nat.card_coe_set_eq]
  calc
    Nat.card {e : NontrivialCoverEdge p |
      (d : V) ∈ nontrivialCoverEnds D hp hfirst hlast e} =
      Nat.card (H.incidenceSet (some d)) :=
      Nat.card_congr (cycleCoverIncidenceEquiv D hp hfirst hlast d).symm
    _ = 2 := hincidence

theorem reachable_cycle_of_cycle_subwalk [DecidableEq V]
    {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
    {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
    (hp : p.IsHamiltonianCycle)
    (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
    (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
    (d : c.componentVertices D)
    (q : (G.contractOutside (c.componentVertices D)).square.Walk (some d) none)
    (hq : ∀ e ∈ q.edges, e ∈ p.edges) :
    ∃ w ∈ c.support,
      (nontrivialCoverMultigraph D hp hfirst hlast).underlying.Reachable d w := by
  cases hqdef : q with
  | @cons _ z _ hz q' =>
      have hedge_mem : s(some d, z) ∈ p.edges := by
        apply hq
        rw [hqdef, SimpleGraph.Walk.edges_cons]
        exact List.mem_cons_self
      let e : CycleCoverEdge p := cycleCoverEdgeOfMem p hedge_mem
      cases z with
      | none =>
          have hnone : none ∈ (e : Sym2 (Option (c.componentVertices D))) := by
            exact Sym2.mem_iff.mpr (Or.inr rfl)
          let i : BadCycleIncidence p :=
            ⟨e, d, Sym2.mem_iff.mpr (Or.inl rfl),
              IsGoodCycleCoverEdge.not_of_none_mem e hnone⟩
          refine ⟨i.attachment D hp hfirst hlast,
            i.attachment_mem D hp hfirst hlast, ?_⟩
          apply Adj.reachable
          apply (nontrivialCoverMultigraph D hp hfirst hlast).underlying_adj.mpr
          exact ⟨Sum.inr i, rfl⟩
      | some d' =>
          by_cases hgood : G.square.Adj d d'
          · have heq : (e : Sym2 (Option (c.componentVertices D))) =
                s(some d, some d') := rfl
            have hgood_edge : IsGoodCycleCoverEdge e := ⟨d, d', heq, hgood⟩
            let g : {e : CycleCoverEdge p // IsGoodCycleCoverEdge e} :=
              ⟨e, hgood_edge⟩
            have hadj : (nontrivialCoverMultigraph D hp hfirst hlast).underlying.Adj d d' := by
              apply (nontrivialCoverMultigraph D hp hfirst hlast).underlying_adj.mpr
              exact ⟨Sum.inl g,
                nontrivialCoverEnds_good_eq D hp hfirst hlast e hgood_edge d d' heq⟩
            have htail : ∀ f ∈ q'.edges, f ∈ p.edges := by
              intro f hf
              apply hq f
              rw [hqdef, SimpleGraph.Walk.edges_cons]
              exact List.mem_cons_of_mem _ hf
            obtain ⟨w, hwc, hw⟩ :=
              reachable_cycle_of_cycle_subwalk D hp hfirst hlast d' q' htail
            exact ⟨w, hwc, hadj.reachable.trans hw⟩
          · have hnot_good : ¬IsGoodCycleCoverEdge e := by
              intro h
              exact hgood (IsGoodCycleCoverEdge.adj_of_eq e h d d' rfl)
            let i : BadCycleIncidence p :=
              ⟨e, d, Sym2.mem_iff.mpr (Or.inl rfl), hnot_good⟩
            refine ⟨i.attachment D hp hfirst hlast,
              i.attachment_mem D hp hfirst hlast, ?_⟩
            apply Adj.reachable
            apply (nontrivialCoverMultigraph D hp hfirst hlast).underlying_adj.mpr
            exact ⟨Sum.inr i, rfl⟩
termination_by q.length
decreasing_by
  rw [hqdef, SimpleGraph.Walk.length_cons]
  omega

theorem nontrivialCoverMultigraph_reachable_cycle [DecidableEq V]
    {c : G.Walk x x} (D : c.outsideGraph.ConnectedComponent)
    {p : (G.contractOutside (c.componentVertices D)).square.Walk none none}
    (hp : p.IsHamiltonianCycle)
    (hfirst : (G.contractOutside (c.componentVertices D)).Adj none p.snd)
    (hlast : (G.contractOutside (c.componentVertices D)).Adj p.penultimate none)
    (d : c.componentVertices D) :
    ∃ w ∈ c.support,
      (nontrivialCoverMultigraph D hp hfirst hlast).underlying.Reachable d w := by
  let r := p.rotate (some d) (hp.mem_support (some d))
  have hnone : none ∈ r.support := by
    rw [p.mem_support_rotate_iff]
    exact hp.mem_support none
  let q := r.takeUntil none hnone
  have hq : ∀ e ∈ q.edges, e ∈ p.edges := by
    intro e he
    have her : e ∈ r.edges := r.edges_takeUntil_subset_edges hnone he
    exact (p.rotate_edges (some d) (hp.mem_support (some d))).mem_iff.mp her
  exact reachable_cycle_of_cycle_subwalk D hp hfirst hlast d q hq

/-- A strong Hamiltonian cycle in a nontrivial component contraction yields the Step A trail
cover for that component. -/
theorem ComponentTrailCover.exists_of_contractOutside_strongCycle
    [Finite V] [DecidableEq V] {c : G.Walk x x}
    (D : c.outsideGraph.ConnectedComponent) [Fintype (c.componentVertices D)]
    (hstrong : (G.contractOutside (c.componentVertices D)).HasStrongSquareCycle none) :
    Nonempty (c.ComponentTrailCover D) := by
  classical
  obtain ⟨p, hp, hfirst, hlast⟩ := hstrong
  let M := nontrivialCoverMultigraph D hp hfirst hlast
  refine ⟨{
    Edge := NontrivialCoverEdge p
    edge_finite := nontrivialCoverEdgeFinite
    multigraph := M
    square_adj := nontrivialCoverEnds_square_adj D hp hfirst hlast
    meets_component := nontrivialCoverEnds_meets_component D hp hfirst hlast
    endpoints_mem := nontrivialCoverEnds_endpoints_mem D hp hfirst hlast
    cycle_edge := nontrivialCoverEnds_cycle_edge D hp hfirst hlast
    degree_eq_two := ?_
    reachable_cycle := ?_ }⟩
  · intro v hv
    let d : c.componentVertices D := ⟨v, hv⟩
    exact nontrivialCoverMultigraph_degree_eq_two D hp hfirst hlast d
  · intro v hv
    let d : c.componentVertices D := ⟨v, hv⟩
    exact nontrivialCoverMultigraph_reachable_cycle D hp hfirst hlast d

end Walk
end SimpleGraph
