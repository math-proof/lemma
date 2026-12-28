module
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Star
public import Mathlib.Data.Nat.Choose.Sum
public import Def.Combinatorics.Enumerative.LunnonDimensionDecomposition.Part6


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/Enumerative/LunnonDimensionDecomposition.lean -/
section

namespace MetaMathlibExt

open scoped BigOperators

lemma compress_expand_aux2 (d : ℕ) (A : Finset (Fin d))
    (y : latticeCell A.card) :
    compressCell_aux2 d A (expandCell_aux2 d A y) = y := by
  funext i
  simp only [compressCell_aux2, expandCell_aux2]
  have hmem : ((Finset.orderIsoOfFin A rfl i : ↥A).val) ∈ A :=
    (Finset.orderIsoOfFin A rfl i).property
  rw [dite_eq_left hmem]
  have heq : (⟨((Finset.orderIsoOfFin A rfl i : ↥A).val), hmem⟩ : ↥A) =
      Finset.orderIsoOfFin A rfl i := Subtype.ext rfl
  rw [heq, OrderIso.symm_apply_apply]

lemma expand_compress_aux2 (d : ℕ) (A : Finset (Fin d))
    (x : latticeCell d) (hz : ∀ k : Fin d, k ∉ A → x k = 0) :
    expandCell_aux2 d A (compressCell_aux2 d A x) = x := by
  funext k
  simp only [expandCell_aux2, compressCell_aux2]
  by_cases hk : k ∈ A
  · rw [dite_eq_left hk]
    obtain ⟨i, hi⟩ := (Finset.orderIsoOfFin A rfl).surjective ⟨k, hk⟩
    have hsym : (Finset.orderIsoOfFin A rfl).symm ⟨k, hk⟩ = i := by
      rw [← hi]
      exact OrderIso.symm_apply_apply (Finset.orderIsoOfFin A rfl) i
    rw [hsym, hi]
  · rw [dite_eq_right hk, hz k hk]

lemma compress_preserves_adj_aux2 (d : ℕ) (A : Finset (Fin d))
    (x y : latticeCell d)
    (hxz : ∀ k : Fin d, k ∉ A → x k = 0)
    (hyz : ∀ k : Fin d, k ∉ A → y k = 0)
    (h : faceAdjacent d x y) :
    faceAdjacent A.card (compressCell_aux2 d A x) (compressCell_aux2 d A y) := by
  obtain ⟨k', hagree, hstep⟩ := h
  have hdiff : x k' ≠ y k' := by
    rcases hstep with h | h <;> omega
  have hk'A : k' ∈ A := by
    by_contra hnotin
    rw [hxz k' hnotin, hyz k' hnotin] at hdiff
    exact hdiff rfl
  let e := Finset.orderIsoOfFin A rfl
  obtain ⟨i', hi'⟩ := e.surjective ⟨k', hk'A⟩
  refine ⟨i', ?_, ?_⟩
  · intro j hj
    change x ((e j : ↥A).val) = y ((e j : ↥A).val)
    apply hagree
    intro heq
    apply hj
    have hval : ((e i' : ↥A).val) = k' := congrArg Subtype.val hi'
    have heq' : e j = e i' := by
      apply Subtype.ext
      show ((e j : ↥A).val) = ((e i' : ↥A).val)
      rw [heq, hval]
    exact e.injective heq'
  · change (y ((e i' : ↥A).val) = x ((e i' : ↥A).val) + 1 ∨
      x ((e i' : ↥A).val) = y ((e i' : ↥A).val) + 1)
    have hval : ((e i' : ↥A).val) = k' := congrArg Subtype.val hi'
    rw [hval]
    exact hstep

lemma expand_preserves_adj_aux2 (d : ℕ) (A : Finset (Fin d))
    (y1 y2 : latticeCell A.card)
    (h : faceAdjacent A.card y1 y2) :
    faceAdjacent d (expandCell_aux2 d A y1) (expandCell_aux2 d A y2) := by
  obtain ⟨i', hagree, hstep⟩ := h
  let e := Finset.orderIsoOfFin A rfl
  have hk' : ((e i' : ↥A).val) ∈ A := (e i').property
  refine ⟨(e i' : ↥A).val, ?_, ?_⟩
  · intro j hj
    show expandCell_aux2 d A y1 j = expandCell_aux2 d A y2 j
    simp only [expandCell_aux2]
    by_cases hjA : j ∈ A
    · rw [dite_eq_left hjA, dite_eq_left hjA]
      have hne : e.symm ⟨j, hjA⟩ ≠ i' := by
        intro heq
        apply hj
        have h1 : e (e.symm ⟨j, hjA⟩) = (⟨j, hjA⟩ : ↥A) :=
          OrderIso.apply_symm_apply e _
        rw [heq] at h1
        have h2 : ((e i' : ↥A).val) = j := congrArg Subtype.val h1
        exact h2.symm
      exact hagree _ hne
    · rw [dite_eq_right hjA, dite_eq_right hjA]
  · have hY1 : expandCell_aux2 d A y1 ((e i' : ↥A).val) = y1 i' := by
      simp only [expandCell_aux2]
      rw [dite_eq_left hk']
      have heq : (⟨((e i' : ↥A).val), hk'⟩ : ↥A) = e i' := Subtype.ext rfl
      rw [heq, OrderIso.symm_apply_apply]
    have hY2 : expandCell_aux2 d A y2 ((e i' : ↥A).val) = y2 i' := by
      simp only [expandCell_aux2]
      rw [dite_eq_left hk']
      have heq : (⟨((e i' : ↥A).val), hk'⟩ : ↥A) = e i' := Subtype.ext rfl
      rw [heq, OrderIso.symm_apply_apply]
    rw [hY2, hY1]
    exact hstep

lemma zero_outside_of_not_mem_support_aux (d : ℕ) (S : Finset (latticeCell d))
    (hC : isCanonicalCells d S) (k : Fin d) (hk : k ∉ supportFinset_aux d S)
    (x : latticeCell d) (hx : x ∈ S) : x k = 0 := by
  simp only [supportFinset_aux, Finset.mem_filter, Finset.mem_univ, true_and,
    not_exists] at hk
  have hall : ∀ y ∈ S, x k = y k := by
    intro y hy
    by_contra hne
    exact hk x ⟨hx, y, hy, hne⟩
  obtain ⟨x0, hx0, hx0k⟩ := (hC k).1
  have h := hall x0 hx0
  rw [hx0k] at h
  exact h

private lemma polyGraph_connected_aux (d : ℕ) (S : Finset (latticeCell d))
    (hP : isPolycubeCells d S) : (polyGraph_aux d S).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  obtain ⟨x0, hx0⟩ := hP.1
  refine ⟨⟨x0, hx0⟩, fun v => ?_⟩
  rw [SimpleGraph.reachable_iff_reflTransGen]
  obtain ⟨y, hy⟩ := v
  have hRT := hP.2 x0 hx0 y hy
  have lift : ∀ (z : latticeCell d)
    (h : Relation.ReflTransGen
      (fun a b : latticeCell d => faceAdjacent d a b ∧ a ∈ S ∧ b ∈ S) x0 z)
    (hz : z ∈ S),
      Relation.ReflTransGen (fun a b : ↥S => (polyGraph_aux d S).Adj a b)
        ⟨x0, hx0⟩ ⟨z, hz⟩ :=
    fun z h => Relation.ReflTransGen.rec
      (motive := fun z _ => ∀ hz : z ∈ S,
        Relation.ReflTransGen (fun a b : ↥S => (polyGraph_aux d S).Adj a b)
          ⟨x0, hx0⟩ ⟨z, hz⟩)
      (fun hz => by
        have he : (⟨x0, hx0⟩ : ↥S) = ⟨x0, hz⟩ := Subtype.ext rfl
        rw [he])
      (fun (hprev : Relation.ReflTransGen _ x0 _) (hstep : faceAdjacent d _ _ ∧ _ ∈ S ∧ _ ∈ S)
        (ih : ∀ hz, _) (hz : _ ∈ S) => by
        obtain ⟨hadj, hbS, _hcS⟩ := hstep
        have ih' := ih hbS
        have hsingle : (polyGraph_aux d S).Adj ⟨_, hbS⟩ (⟨_, hz⟩ : ↥S) := hadj
        exact ih'.tail hsingle)
      h
  exact lift y hRT hy

private lemma faceAdjacent_axis_unique_aux2 (d : ℕ) (x y : latticeCell d) (k k' : Fin d)
    (hagree : ∀ j : Fin d, j ≠ k' → x j = y j)
    (hdiff : x k ≠ y k) : k = k' := by
  by_contra hne
  exact hdiff (hagree k hne)

private lemma walk_exists_edge_diff_generic_aux (d : ℕ) (S : Finset (latticeCell d))
    (G : SimpleGraph ↥S) (k : Fin d)
    {a b : ↥S} (w : G.Walk a b)
    (hdiff : ((a : latticeCell d) k) ≠ ((b : latticeCell d) k)) :
    ∃ e ∈ w.edges, ∃ u v : ↥S, e = s(u, v) ∧ G.Adj u v ∧
      ((u : latticeCell d) k) ≠ ((v : latticeCell d) k) := by
  induction w with
  | nil => simp at hdiff
  | @cons u v w hadj tail ih =>
    by_cases heq : ((u : latticeCell d) k) = ((v : latticeCell d) k)
    · have hdiff' : ((v : latticeCell d) k) ≠ ((w : latticeCell d) k) := by omega
      obtain ⟨e, he, u', v', heq2, hadj', hne⟩ := ih hdiff'
      refine ⟨e, ?_, u', v', heq2, hadj', hne⟩
      rw [SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_of_mem _ he
    · refine ⟨s(u, v), ?_, u, v, rfl, hadj, heq⟩
      simp [SimpleGraph.Walk.edges_cons]

private lemma support_card_lt_aux (d n : ℕ) (S : Finset (latticeCell d))
    (hP : isPolycubeCells d S) (hn : S.card = n) :
    (supportFinset_aux d S).card < n := by
  classical
  have hconn := polyGraph_connected_aux d S hP
  obtain ⟨T, hle, hTree⟩ := SimpleGraph.Connected.exists_isTree_le hconn
  have : DecidableEq ↥S := Classical.typeDecidableEq _
  have : DecidableRel T.Adj := Classical.decRel _
  have := SimpleGraph.fintypeEdgeSet T
  have hcard := hTree.card_edgeFinset
  rw [Fintype.card_coe, hn] at hcard
  let axisSet : Sym2 ↥S → Finset (Fin d) := fun e =>
    Finset.univ.filter (fun k => ∃ u v : ↥S, e = s(u, v) ∧ T.Adj u v ∧
      ((u : latticeCell d) k) ≠ ((v : latticeCell d) k))
  have haxis1 : ∀ e ∈ T.edgeFinset, (axisSet e).card ≤ 1 := by
    intro e he
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [axisSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨u1, v1, he1, hadj1, hne1⟩ := ha
    obtain ⟨u2, v2, he2, hadj2, hne2⟩ := hb
    have hf1 : faceAdjacent d (u1 : latticeCell d) (v1 : latticeCell d) := hle hadj1
    obtain ⟨k1, hagree1, _⟩ := hf1
    have ha1 : a = k1 := faceAdjacent_axis_unique_aux2 d _ _ a k1 hagree1 hne1
    have heq : s(u1, v1) = s(u2, v2) := by rw [← he1, ← he2]
    rw [Sym2.eq_iff] at heq
    obtain ⟨rfl, rfl⟩ | ⟨h1, h2⟩ := heq
    · have hne1' : ((u1 : latticeCell d) b) ≠ ((v1 : latticeCell d) b) := hne2
      have hb1 : b = k1 := faceAdjacent_axis_unique_aux2 d _ _ b k1 hagree1 hne1'
      omega
    · subst h1
      subst h2
      simp only [ne_eq] at hne2
      have hne1' : ((u1 : latticeCell d) b) ≠ ((v1 : latticeCell d) b) := Ne.symm hne2
      have hb1 : b = k1 := faceAdjacent_axis_unique_aux2 d _ _ b k1 hagree1 hne1'
      omega
  have hsub : supportFinset_aux d S ⊆ T.edgeFinset.biUnion axisSet := by
    intro k hk
    simp only [supportFinset_aux, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨x, hx, y, hy, hxy⟩ := hk
    have hTconn := hTree.connected
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at hTconn
    obtain ⟨r, hr⟩ := hTconn
    have hreach : T.Reachable ⟨x, hx⟩ ⟨y, hy⟩ :=
      (hr ⟨x, hx⟩).symm.trans (hr ⟨y, hy⟩)
    have hex : ∃ w : T.Walk ⟨x, hx⟩ ⟨y, hy⟩,
      ∃ e ∈ w.edges, ∃ u v : ↥S, e = s(u, v) ∧ T.Adj u v ∧
        ((u : latticeCell d) k) ≠ ((v : latticeCell d) k) := by
      refine hreach.elim_path (fun p => ?_)
      obtain ⟨w, _hw⟩ := p
      have hdiff : (((⟨x, hx⟩ : ↥S) : latticeCell d) k) ≠
        (((⟨y, hy⟩ : ↥S) : latticeCell d) k) := hxy
      refine ⟨w, walk_exists_edge_diff_generic_aux d S T k w hdiff⟩
    obtain ⟨w, e, he, u, v, heq, hadj, hne⟩ := hex
    have hedge : e ∈ T.edgeSet := w.edges_subset_edgeSet he
    have hefin : e ∈ T.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hedge
    exact Finset.mem_biUnion.mpr ⟨e, hefin, by
      simp only [axisSet, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨u, v, heq, hadj, hne⟩⟩
  have h1 : (supportFinset_aux d S).card ≤ (T.edgeFinset.biUnion axisSet).card :=
    Finset.card_le_card hsub
  have h2 : (T.edgeFinset.biUnion axisSet).card ≤
    ∑ e ∈ T.edgeFinset, (axisSet e).card := Finset.card_biUnion_le
  have hsum : ∑ e ∈ T.edgeFinset, (axisSet e).card ≤ T.edgeFinset.card := by
    calc ∑ e ∈ T.edgeFinset, (axisSet e).card
      ≤ ∑ _e ∈ T.edgeFinset, 1 := Finset.sum_le_sum haxis1
      _ = T.edgeFinset.card := by simp
  omega

lemma properDimension_lt_aux (d n : ℕ) (P : fixedPolycube d n) :
    properDimension d P.val < n := by
  rw [properDimension_eq_support_aux]
  exact support_card_lt_aux d n P.val P.2.1 P.2.2.1

lemma vanish_DX_ge_aux (n i : ℕ) (h : n ≤ i) : properFixedPolycubeCount n i = 0 := by
  unfold properFixedPolycubeCount
  rw [Nat.card_eq_zero]
  left
  constructor
  intro Q
  obtain ⟨P, hP⟩ := Q
  -- P : fixedPolycube i n with properDimension = i, but < n ≤ i contradiction
  have hlt := properDimension_lt_aux i n P
  omega

end MetaMathlibExt
end
