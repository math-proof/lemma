module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open SimpleGraph


/--
[Connected.exists_isEulerian](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/EulerCircuit.lean)
-/
@[path]
private lemma main
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
-- given
  (h_G : G.Connected)
  (h_even : ∀ v, Even (G.degree v)) :
-- imply
  ∃ (u : V) (p : G.Walk u u), p.IsEulerian := by
-- proof
  classical
  let _ : Nonempty V := h_G.nonempty
  obtain ⟨u, v, p, hp, hmax⟩ :=
    SimpleGraph.Walk.exists_isTrail_forall_isTrail_length_le_length G
  have hend : ∀ w, G.Adj v w → s(v, w) ∈ p.edges := by
    intro w hvw
    by_contra hvw_edges
    have hp' : (p.concat hvw).IsTrail := hp.concat hvw hvw_edges
    have hle := hmax u w (p.concat hvw) hp'
    simp only [SimpleGraph.Walk.length_concat] at hle
    omega
  have huv : u = v := by
    by_contra huv
    have hinc : hp.edgesFinset.filter (v ∈ ·) = G.incidenceFinset v := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_incidenceFinset,
        mk'_mem_incidenceSet_iff, Sym2.mem_iff]
      constructor
      ·
        rintro ⟨he, hve⟩
        exact ⟨p.edges_subset_edgeSet he, hve⟩
      ·
        rintro ⟨hab, rfl | rfl⟩
        · exact ⟨hend b hab, Or.inl rfl⟩
        ·
          refine ⟨?_, Or.inr rfl⟩
          change s(a, v) ∈ p.edges
          rw [Sym2.eq_swap]
          exact hend a hab.symm
    have hcount : p.edges.countP (v ∈ ·) = G.degree v := calc
      _ = (hp.edgesFinset.filter (v ∈ ·)).card := by
        rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
        change Multiset.card _ = Multiset.card _
        rw [Finset.filter_val]
      _ = (G.incidenceFinset v).card := congrArg Finset.card hinc
      _ = G.degree v := G.card_incidenceFinset_eq_degree v
    refine ((hp.even_countP_edges_iff v).mp ?_ huv).2 rfl
    rw [hcount]
    exact h_even v
  subst v
  have hno_extend : ∀ {x y}, x ∈ p.support → G.Adj x y →
    s(x, y) ∉ p.edges → False := by
    intro x y hx hxy hxy_edges
    have hrotate : (p.rotate x hx).IsTrail := hp.rotate hx
    have hxy_rotate : s(x, y) ∉ (p.rotate x hx).edges := by
      intro hmem
      exact hxy_edges ((p.rotate_edges x hx).mem_iff.mp hmem)
    have hlonger : ((p.rotate x hx).concat hxy).IsTrail :=
      hrotate.concat hxy hxy_rotate
    have hle := hmax x y ((p.rotate x hx).concat hxy) hlonger
    simp only [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_rotate] at hle
    omega
  refine ⟨u, p, hp.isEulerian_of_forall_mem ?_⟩
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he
    by_contra hab_edges
    obtain ⟨q⟩ := h_G u a
    have hreach : ∀ {x y} (q : G.Walk x y), x ∈ p.support →
      y ∈ p.support ∨
        ∃ z w, z ∈ p.support ∧ G.Adj z w ∧ s(z, w) ∉ p.edges := by
      intro x y q hx
      induction q with
      | nil => exact Or.inl hx
      | @cons x z y hxz q ih =>
        if hxz_edges : s(x, z) ∈ p.edges then
          exact ih (p.snd_mem_support_of_mem_edges hxz_edges)
        else
          exact Or.inr ⟨x, z, hx, hxz, hxz_edges⟩
    obtain ha | ⟨x, y, hx, hxy, hxy_edges⟩ := hreach q p.start_mem_support
    · exact hno_extend ha hab hab_edges
    · exact hno_extend hx hxy hxy_edges

/--
[ConnectedSupport.exists_isEulerian](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/EulerCircuit.lean)
-/
@[path]
private lemma connectedSupport_exists_isEulerian
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
-- given
  (h_G : (G.induce G.support).Connected)
  (h_even : ∀ v, Even (G.degree v)) :
-- imply
  ∃ (u : V) (p : G.Walk u u), p.IsEulerian := by
-- proof
  classical
  have hind_even : ∀ v : G.support, Even ((G.induce G.support).degree v) := by
    intro v
    rw [G.degree_induce_support]
    exact h_even v
  obtain ⟨u, p, hp⟩ := main h_G hind_even
  let f := (SimpleGraph.Embedding.induce (G := G) G.support).toHom
  let q := p.map f
  refine ⟨u.1, q, ?_⟩
  have hf : Function.Injective (fun x => f x) := by
    intro a b hab
    exact Subtype.ext hab
  apply (hp.isTrail.map hf).isEulerian_of_forall_mem
  intro e he
  induction e using Sym2.inductionOn with
  | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp he
    have ha : a ∈ G.support := G.mem_support.mpr ⟨b, hab⟩
    have hb : b ∈ G.support := G.mem_support.mpr ⟨a, hab.symm⟩
    let a' : G.support := ⟨a, ha⟩
    let b' : G.support := ⟨b, hb⟩
    have hab' : (G.induce G.support).Adj a' b' := hab
    have hedge' : s(a', b') ∈ (G.induce G.support).edgeSet :=
      (G.induce G.support).mem_edgeSet.mpr hab'
    have hpedge : s(a', b') ∈ p.edges := hp.mem_edges_iff.mpr hedge'
    rw [SimpleGraph.Walk.edges_map]
    apply List.mem_map.mpr
    exact ⟨s(a', b'), hpedge, by simp [f, a', b']⟩

/--
[Walk.IsEulerian.countP_edges_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/EulerCircuit.lean)
-/
@[path]
private lemma walk_isEulerian_countP_edges_eq_degree
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v x : V}
  {p : G.Walk u v}
-- given
  (h_p : p.IsEulerian) :
-- imply
  p.edges.countP (x ∈ ·) = G.degree x := by
-- proof
  calc
    _ = (h_p.isTrail.edgesFinset.filter (x ∈ ·)).card := by
      rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
      change Multiset.card _ = Multiset.card _
      rw [Finset.filter_val]
    _ = (G.incidenceFinset x).card := by
      rw [h_p.edgesFinset_eq, G.incidenceFinset_eq_filter]
    _ = G.degree x := G.card_incidenceFinset_eq_degree x

/--
[support_subset_graph_support](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/EulerCircuit.lean)
-/
@[path]
private lemma walk_support_subset_graph_support {G : SimpleGraph V}
  {u v : V}
-- given
  (p : G.Walk u v)
  (h_u : u ∈ G.support) :
-- imply
  ∀ z ∈ p.support, z ∈ G.support := by
-- proof
  classical
  induction p with
  | nil =>
    simpa using h_u
  | @cons u w v huw p ih =>
    intro z hz
    rw [Walk.support_cons] at hz
    simp only [List.mem_cons] at hz
    obtain rfl | hz := hz
    · exact G.mem_support.mpr ⟨w, huw⟩
    ·
      apply ih (G.mem_support.mpr ⟨u, huw.symm⟩)
      exact hz

/--
[Reachable.induce_support](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/EulerCircuit.lean)
-/
@[path]
private lemma reachable_induce_support
  {G : SimpleGraph V}
  {u v : V}
-- given
  (h : G.Reachable u v)
  (h_u : u ∈ G.support)
  (h_v : v ∈ G.support) :
-- imply
  (G.induce G.support).Reachable ⟨u, h_u⟩ ⟨v, h_v⟩ := by
-- proof
  obtain ⟨p⟩ :=
    h
  let q := p.induce G.support (walk_support_subset_graph_support p h_u)
  exact ⟨q⟩


public abbrev SimpleGraph.Connected.exists_isEulerian
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
-- given
  (hG : G.Connected)
  (heven : ∀ v, Even (G.degree v)) :
-- imply
  ∃ (u : V) (p : G.Walk u u), p.IsEulerian :=
-- proof
  main hG heven

public abbrev SimpleGraph.ConnectedSupport.exists_isEulerian
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
-- given
  (hG : (G.induce G.support).Connected)
  (heven : ∀ v, Even (G.degree v)) :
-- imply
  ∃ (u : V) (p : G.Walk u u), p.IsEulerian :=
-- proof
  connectedSupport_exists_isEulerian hG heven

public abbrev SimpleGraph.Walk.IsEulerian.countP_edges_eq_degree
  [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {u v : V}
  {p : G.Walk u v}
  {x : V}
-- given
  (hp : p.IsEulerian) :
-- imply
  p.edges.countP (x ∈ ·) = G.degree x :=
-- proof
  walk_isEulerian_countP_edges_eq_degree hp

public abbrev SimpleGraph.Walk.support_subset_graph_support {V : Type*} {G : SimpleGraph V}
  {u v : V}
-- given
  (p : G.Walk u v)
  (hu : u ∈ G.support) :
-- imply
  ∀ z ∈ p.support, z ∈ G.support :=
-- proof
  walk_support_subset_graph_support p hu

public abbrev SimpleGraph.Reachable.induce_support
  {G : SimpleGraph V}
  {u v : V}
-- given
  (h : G.Reachable u v)
  (hu : u ∈ G.support)
  (hv : v ∈ G.support) :
-- imply
  (G.induce G.support).Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
-- proof
  reachable_induce_support h hu hv


-- created on 2026-10-20
-- updated on 2026-12-17
