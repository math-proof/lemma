module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.Combinatorics.SimpleGraph.HypercubeExtremal
open SimpleGraph
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[hypercubeGraph_adj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {x y : Fin n → Bool} :
-- imply
  (hypercubeGraph n).Adj x y ↔ ∃! i, x i ≠ y i := by
-- proof
  unfold hypercubeGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · obtain ⟨i, hi, huniq⟩ := h
      exact ⟨i, Ne.symm hi, fun j hj => huniq j (Ne.symm hj)⟩
  · intro h
    have hne : x ≠ y := by
      obtain ⟨i, hi, _⟩ := h
      exact fun heq => hi (congrFun heq i)
    exact ⟨hne, Or.inl h⟩


/--
[hypercubeGraph_adj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
public abbrev SimpleGraph.hypercubeGraph_adj := @_root_.main


/--
[hypercubeGraph_zero_not_adj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma hypercubeGraph_zero_not_adj_path
  {x y : Fin 0 → Bool} :
-- imply
  ¬ (hypercubeGraph 0).Adj x y := by
-- proof
  rw [main]
  rintro ⟨i, _, _⟩
  exact Fin.elim0 i


/--
[hypercubeGraph_zero_not_adj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
public abbrev SimpleGraph.hypercubeGraph_zero_not_adj := @_root_.hypercubeGraph_zero_not_adj_path


/--
[hypercubeGraph_one_adj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma hypercubeGraph_one_adj_path
  :
-- imply
  (hypercubeGraph 1).Adj (fun _ => true) (fun _ => false) := by
-- proof
  rw [main]
  exact ⟨0, by simp, fun j _ => Subsingleton.elim j 0⟩


/--
[hypercubeGraph_one_adj](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
public abbrev SimpleGraph.hypercubeGraph_one_adj := @_root_.hypercubeGraph_one_adj_path


/--
[hypercubeGraph_zero_edgeSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma hypercubeGraph_zero_edgeSet_path
  :
-- imply
  (hypercubeGraph 0).edgeSet = ∅ := by
-- proof
  rw [SimpleGraph.edgeSet_eq_empty]
  ext x y
  constructor
  · exact hypercubeGraph_zero_not_adj_path x y
  · intro h
    simp at h


/--
[hypercubeGraph_zero_edgeSet](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
public abbrev SimpleGraph.hypercubeGraph_zero_edgeSet := @_root_.hypercubeGraph_zero_edgeSet_path


/--
[hypercubeGraph_subgraph_edgeSet_ncard_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma hypercubeGraph_subgraph_edgeSet_ncard_le_path
  {n : ℕ}
  {S : Subgraph (hypercubeGraph n)} :
-- imply
  S.edgeSet.ncard ≤ (hypercubeGraph n).edgeSet.ncard :=
-- proof
  Set.ncard_le_ncard S.edgeSet_subset (Set.toFinite _)


/--
[hypercubeGraph_subgraph_edgeSet_ncard_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
public abbrev SimpleGraph.hypercubeGraph_subgraph_edgeSet_ncard_le := @_root_.hypercubeGraph_subgraph_edgeSet_ncard_le_path


/--
[le_hypercubeTuranNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma le_hypercubeTuranNumber_path
  {n : ℕ}
  {H : SimpleGraph W}
  {S : Subgraph (hypercubeGraph n)}
-- given
  (hfree : H.Free S.coe) :
-- imply
  S.edgeSet.ncard ≤ hypercubeTuranNumber n H := by
-- proof
  classical
  unfold hypercubeTuranNumber
  have hmem : S.edgeSet.ncard ∈
    ((Finset.range ((hypercubeGraph n).edgeSet.ncard + 1)).filter
      (fun m => ∃ S : Subgraph (hypercubeGraph n), H.Free S.coe ∧ S.edgeSet.ncard = m)) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hypercubeGraph_subgraph_edgeSet_ncard_le_path n S), S, hfree, rfl⟩
  have h := Finset.le_sup hmem (f := id)
  simpa using h


/--
[le_hypercubeTuranNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
public abbrev SimpleGraph.le_hypercubeTuranNumber := @_root_.le_hypercubeTuranNumber_path


/--
[hypercubeTuranNumber_le_edgeSet_ncard](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma hypercubeTuranNumber_le_edgeSet_ncard_path
  {n : ℕ}
  {H : SimpleGraph W} :
-- imply
  hypercubeTuranNumber n H ≤ (hypercubeGraph n).edgeSet.ncard := by
-- proof
  classical
  unfold hypercubeTuranNumber
  apply Finset.sup_le
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨_, S, _, rfl⟩ := hm
  simpa using hypercubeGraph_subgraph_edgeSet_ncard_le_path n S


/--
[hypercubeTuranNumber_le_edgeSet_ncard](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
public abbrev SimpleGraph.hypercubeTuranNumber_le_edgeSet_ncard := @_root_.hypercubeTuranNumber_le_edgeSet_ncard_path


/--
[exists_attains_hypercubeTuranNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma exists_attains_hypercubeTuranNumber_path
  {n : ℕ}
  {H : SimpleGraph W}
-- given
  (hne : ∃ S : Subgraph (hypercubeGraph n), H.Free S.coe) :
-- imply
  ∃ S : Subgraph (hypercubeGraph n),
    H.Free S.coe ∧ S.edgeSet.ncard = hypercubeTuranNumber n H := by
-- proof
  classical
  obtain ⟨S₀, hfree₀⟩ := hne
  have hmem₀ : S₀.edgeSet.ncard ∈
    ((Finset.range ((hypercubeGraph n).edgeSet.ncard + 1)).filter
      (fun m => ∃ S : Subgraph (hypercubeGraph n),
        H.Free S.coe ∧ S.edgeSet.ncard = m)) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hypercubeGraph_subgraph_edgeSet_ncard_le_path n S₀), S₀, hfree₀, rfl⟩
  have hne' : (((Finset.range ((hypercubeGraph n).edgeSet.ncard + 1)).filter
    (fun m => ∃ S : Subgraph (hypercubeGraph n),
      H.Free S.coe ∧ S.edgeSet.ncard = m)) : Finset ℕ).Nonempty :=
    ⟨_, hmem₀⟩
  obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup _ hne' (id : ℕ → ℕ)
  simp only [Finset.mem_filter, Finset.mem_range] at hm
  obtain ⟨_, S, hfree, rfl⟩ := hm
  exact ⟨S, hfree, hsup.symm⟩


/--
[exists_attains_hypercubeTuranNumber](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
public abbrev SimpleGraph.exists_attains_hypercubeTuranNumber := @_root_.exists_attains_hypercubeTuranNumber_path


/--
[hypercubeTuranNumber_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Combinatorics/SimpleGraph/HypercubeExtremal.lean)
-/
@[path]
private lemma hypercubeTuranNumber_zero_path
  {H : SimpleGraph W} :
-- imply
  hypercubeTuranNumber 0 H = 0 := by
-- proof
  have h := hypercubeTuranNumber_le_edgeSet_ncard_path 0 H
  rw [hypercubeGraph_zero_edgeSet_path, Set.ncard_empty] at h
  exact Nat.le_zero.mp h


-- created on 2026-10-20
-- updated on 2026-12-30