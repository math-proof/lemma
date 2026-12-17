module
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.VertexConnectivity
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open SimpleGraph


/--
[isVertexConnected_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean)
-/
@[path]
private lemma main
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V} :
-- imply
  G.IsVertexConnected k ↔
    k < Fintype.card V ∧
    ∀ S : Finset V, S.card < k → (G.induce (S : Set V)ᶜ).Connected :=
-- proof
  Iff.rfl

/--
[IsVertexConnected.card_gt](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean)
-/
@[path]
private lemma card_gt_aux
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V}
-- given
  (h : G.IsVertexConnected k) :
-- imply
  k < Fintype.card V :=
-- proof
  h.1

/--
[IsVertexConnected.connected_induce_compl](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean)
-/
@[path]
private lemma connected_induce_compl_aux
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V}
  {S : Finset V}
-- given
  (h₀ : G.IsVertexConnected k)
  (h₁ : S.card < k) :
-- imply
  (G.induce (S : Set V)ᶜ).Connected :=
-- proof
  h₀.2 S h₁

/--
[IsVertexConnected.connected](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean)
-/
@[path]
private lemma connected_aux
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V}
-- given
  (h : G.IsVertexConnected k)
  (h₀ : k > 0) :
-- imply
  G.Connected := by
-- proof
  have h' := connected_induce_compl_aux (S := ∅) h (by simpa using h₀)
  have hs : (↑(∅ : Finset V) : Set V)ᶜ = Set.univ := by
    ext
    simp
  rw [hs] at h'
  exact G.induceUnivIso.connected_iff.mp h'

/--
[IsVertexConnected.connected_compl_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean)
-/
@[path]
private lemma connected_compl_singleton_aux
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V}
  {v : V}
-- given
  (h : G.IsVertexConnected k)
  (h₀ : k > 1) :
-- imply
  (G.induce (↑({v} : Finset V) : Set V)ᶜ).Connected := by
-- proof
  classical
  exact connected_induce_compl_aux (S := {v}) h (by simpa using h₀)

/--
[IsVertexConnected.two_le_degree](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean)
-/
@[path]
private lemma two_le_degree_aux
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {v : V}
-- given
  (h : G.IsVertexConnected 2) :
-- imply
  G.degree v ≥ 2 := by
-- proof
  classical
  have hcard : 2 < Fintype.card V := card_gt_aux h
  have hconn : G.Connected := connected_aux h (by omega)
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, huv⟩ := exists_adj_iff_not_isIsolated.mpr
    (hconn.preconnected.not_isIsolated v)
  have huv_ne : u ≠ v := (G.ne_of_adj huv).symm
  have hrest : ((Finset.univ.erase u).erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem]
    ·
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    ·
      exact Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩
  obtain ⟨w, hw⟩ := hrest
  rw [Finset.mem_erase, Finset.mem_erase] at hw
  let v' : {x : V // x ∈ (↑({u} : Finset V) : Set V)ᶜ} :=
    ⟨v, by simpa using huv_ne.symm⟩
  let w' : {x : V // x ∈ (↑({u} : Finset V) : Set V)ᶜ} :=
    ⟨w, by simpa using hw.2.1⟩
  let _ : Nontrivial {x : V // x ∈ (↑({u} : Finset V) : Set V)ᶜ} :=
    ⟨v', w', fun h ↦ hw.1 (congrArg Subtype.val h).symm⟩
  have hdel := connected_compl_singleton_aux (v := u) h (by omega)
  obtain ⟨z, hvz⟩ := exists_adj_iff_not_isIsolated.mpr
    (hdel.preconnected.not_isIsolated v')
  have hvzG : G.Adj v z := induce_adj.mp hvz
  have huz : u ≠ z := Ne.symm (by simpa using z.property)
  have hsub : ({u, (z : V)} : Finset V) ⊆ G.neighborFinset v := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [mem_neighborFinset]
    obtain rfl | rfl := ht
    · exact huv
    · exact hvzG
  rw [← card_neighborFinset_eq_degree]
  calc
    _ = ({u, (z : V)} : Finset V).card := (Finset.card_pair huz).symm
    _ ≤ (G.neighborFinset v).card := Finset.card_le_card hsub

/--
[IsVertexConnected.exists_cycle_through](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean)
-/
@[path]
private lemma exists_cycle_through_aux
  [Fintype V]
  {G : SimpleGraph V}
  {x : V}
-- given
  (h : G.IsVertexConnected 2) :
-- imply
  ∃ c : G.Walk x x, c.IsCycle := by
-- proof
  classical
  have hcard : 1 < (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    have := two_le_degree_aux (v := x) h
    omega
  obtain ⟨u, v, hu, hv, huv⟩ := Finset.one_lt_card_iff.mp hcard
  rw [mem_neighborFinset] at hu hv
  let s : Set V := (↑({x} : Finset V) : Set V)ᶜ
  let u' : s := ⟨u, by simpa [s] using (G.ne_of_adj hu).symm⟩
  let v' : s := ⟨v, by simpa [s] using (G.ne_of_adj hv).symm⟩
  obtain ⟨q, hq⟩ :=
    (connected_compl_singleton_aux (v := x) h (by omega)).exists_isPath u' v'
  let p : G.Walk u v := q.map (Embedding.induce s).toHom
  have hp : p.IsPath := hq.map Subtype.val_injective
  have hx : x ∉ p.support := by
    change x ∉ (q.map (Embedding.induce s).toHom).support
    rw [Walk.support_map]
    intro hxmem
    obtain ⟨z, -, hzx⟩ := List.mem_map.mp hxmem
    exact z.property (by simpa [s, hzx])
  let r : G.Walk u x := p.concat hv.symm
  have hr : r.IsPath := hp.concat hx hv.symm
  let c : G.Walk x x := Walk.cons hu r
  refine ⟨c, (Walk.cons_isCycle_iff r hu).mpr ⟨hr, ?_⟩⟩
  intro he
  simp only [r, Walk.edges_concat, List.concat_eq_append, List.mem_append,
    List.mem_singleton] at he
  obtain he | he := he
  · exact hx (p.fst_mem_support_of_mem_edges he)
  ·
    obtain ⟨_, hux⟩ | ⟨_, huv'⟩ := Sym2.eq_iff.mp he
    · exact hu.ne hux.symm
    · exact huv huv'

/--
[isVertexConnected_two_iff](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/VertexConnectivity.lean)
-/
@[path]
private lemma two_iff_eq
  [Fintype V]
  {G : SimpleGraph V} :
-- imply
  G.IsVertexConnected 2 ↔
    Fintype.card V > 2 ∧ G.Connected ∧
    ∀ v, (G.induce (↑({v} : Finset V) : Set V)ᶜ).Connected := by
-- proof
  constructor
  ·
    intro h
    exact ⟨card_gt_aux h, connected_aux h (by omega),
      fun v => connected_compl_singleton_aux (v := v) h (by omega)⟩
  ·
    rintro ⟨hcard, hconn, hdelete⟩
    refine ⟨hcard, fun S hs ↦ ?_⟩
    have hcardS : S.card = 0 ∨ S.card = 1 := by omega
    obtain hzero | hone := hcardS
    ·
      rw [Finset.card_eq_zero.mp hzero]
      have hs : (↑(∅ : Finset V) : Set V)ᶜ = Set.univ := by simp
      rw [hs]
      exact G.induceUnivIso.connected_iff.mpr hconn
    ·
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hone
      exact hdelete v


public abbrev SimpleGraph.isVertexConnected_iff := @main

public abbrev SimpleGraph.IsVertexConnected.card_gt
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V}
  (hG : G.IsVertexConnected k) :
  k < Fintype.card V :=
  card_gt_aux hG

public abbrev SimpleGraph.IsVertexConnected.connected_induce_compl
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V}
  {S : Finset V}
  (hG : G.IsVertexConnected k)
  (hS : S.card < k) :
  (G.induce (S : Set V)ᶜ).Connected :=
  connected_induce_compl_aux hG hS

public abbrev SimpleGraph.IsVertexConnected.connected
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V}
  (hG : G.IsVertexConnected k)
  (hk : 0 < k) :
  G.Connected :=
  connected_aux hG hk

public abbrev SimpleGraph.IsVertexConnected.connected_compl_singleton
  [Fintype V]
  {k : ℕ}
  {G : SimpleGraph V}
  {v : V}
  (hG : G.IsVertexConnected k)
  (hk : 1 < k) :
  (G.induce (↑({v} : Finset V) : Set V)ᶜ).Connected :=
  connected_compl_singleton_aux hG hk

public abbrev SimpleGraph.IsVertexConnected.two_le_degree
  [Fintype V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {v : V}
  (hG : G.IsVertexConnected 2) :
  2 ≤ G.degree v :=
  two_le_degree_aux hG

public abbrev SimpleGraph.IsVertexConnected.exists_cycle_through
  [Fintype V]
  {G : SimpleGraph V}
  {x : V}
  (hG : G.IsVertexConnected 2) :
  ∃ c : G.Walk x x, c.IsCycle :=
  exists_cycle_through_aux hG

public abbrev isVertexConnected_two_iff_eq
  [Fintype V]
  {G : SimpleGraph V} :
  G.IsVertexConnected 2 ↔
    2 < Fintype.card V ∧ G.Connected ∧
    ∀ v, (G.induce (↑({v} : Finset V) : Set V)ᶜ).Connected :=
  two_iff_eq


-- created on 2026-10-20
-- updated on 2026-12-17
