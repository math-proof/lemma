import Mathlib
import Initialize.Tactic.Attr.Basic
open Finset BigOperators


/--
[exists_indepSet_of_sum_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter2/IndependentSets.lean)
-/
@[path]
private lemma main
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} :
-- imply
  ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (↑I : Set V) ∧ ∑ v ∈ S, (1 : ℚ) / ((G.degree v : ℚ) + 1) ≤ ↑I.card := by
-- proof
  induction S using Finset.strongInduction with
  | _ S ih =>
    obtain rfl | h_S := eq_or_ne S ∅
    · exact ⟨∅, empty_subset _, by simp [SimpleGraph.IsIndepSet], by simp⟩
    ·
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr h_S
      obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun w => G.degree w) hne
      set T := {v} ∪ G.neighborFinset v with hT_def
      set S' := S \ T with hS'_def
      have hS'_ssubset : S' ⊂ S := by
        constructor
        · exact sdiff_subset
        ·
          intro h
          have : v ∈ S' := h hv
          simp [hS'_def, hT_def] at this
      obtain ⟨I', hI'sub, hI'indep, hI'bound⟩ := ih S' hS'_ssubset
      have hv_notin_I' : v ∉ I' := by
        intro hv'
        have := hI'sub hv'
        simp [hS'_def, hT_def] at this
      refine ⟨insert v I', ?_, ?_, ?_⟩
      ·
        intro w hw
        simp only [mem_insert] at hw
        obtain rfl | hw := hw
        · exact hv
        · exact sdiff_subset (hI'sub hw)
      ·
        rw [SimpleGraph.isIndepSet_iff]
        intro a ha b hb hab
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at ha hb
        obtain rfl | ha := ha
        ·
          obtain rfl | hb := hb
          · exact absurd rfl hab
          ·
            intro hadj
            have hb' := hI'sub hb
            simp only [hS'_def, hT_def, mem_sdiff, mem_union, mem_singleton,
              SimpleGraph.mem_neighborFinset] at hb'
            exact hb'.2 (Or.inr hadj)
        ·
          obtain rfl | hb := hb
          ·
            intro hadj
            have ha' := hI'sub ha
            simp only [hS'_def, hT_def, mem_sdiff, mem_union, mem_singleton,
              SimpleGraph.mem_neighborFinset] at ha'
            exact ha'.2 (Or.inr ((G.adj_comm _ a).mpr hadj))
          · exact hI'indep (mem_coe.mpr ha) (mem_coe.mpr hb) hab
      ·
        rw [Finset.card_insert_of_notMem hv_notin_I']
        have hsum : ∑ w ∈ S, (1 : ℚ) / ((G.degree w : ℚ) + 1) =
          ∑ w ∈ S', (1 : ℚ) / ((G.degree w : ℚ) + 1) +
          ∑ w ∈ S ∩ T, (1 : ℚ) / ((G.degree w : ℚ) + 1) := by
          rw [← Finset.sum_union (disjoint_sdiff_inter S T)]
          congr 1
          exact (sdiff_union_inter S T).symm
        rw [hsum]
        have hremoved : ∑ w ∈ S ∩ T, (1 : ℚ) / ((G.degree w : ℚ) + 1) ≤ 1 := by
          have hcard : (S ∩ T).card ≤ G.degree v + 1 := calc
            _ ≤ T.card := card_le_card inter_subset_right
            _ = G.degree v + 1 := by
              simp only [hT_def,
                card_union_of_disjoint (G.singleton_disjoint_neighborFinset v),
                card_singleton, G.card_neighborFinset_eq_degree]
              ring
          have hbnd : ∀ w ∈ S ∩ T,
            (1 : ℚ) / ((G.degree w : ℚ) + 1) ≤ 1 / ((G.degree v : ℚ) + 1) := by
            intro w hw
            exact Nat.one_div_le_one_div (hmin w (mem_inter.mp hw).1)
          have hdv_ne : (G.degree v : ℚ) + 1 ≠ 0 := by positivity
          calc
            _ ≤ (S ∩ T).card • (1 / ((G.degree v : ℚ) + 1)) :=
              sum_le_card_nsmul _ _ _ hbnd
            _ ≤ (G.degree v + 1) • (1 / ((G.degree v : ℚ) + 1)) := by
              rw [nsmul_eq_mul, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
            _ = 1 := by
              simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using mul_div_cancel₀ 1 hdv_ne
        have hcast : (↑(I'.card + 1) : ℚ) = (↑I'.card : ℚ) + 1 := by exact_mod_cast rfl
        linarith [hcast]

private lemma caro_wei
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  ∃ I : Finset V, G.IsIndepSet (↑I : Set V) ∧ ∑ v : V, (1 : ℚ) / ((G.degree v : ℚ) + 1) ≤ ↑I.card := by
-- proof
  obtain ⟨I, _, hind, hcard⟩ := main (G := G) (S := Finset.univ)
  exact ⟨I, hind, hcard⟩

private lemma sum_compl_deg_eq
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  ∑ v : V, (1 : ℚ) / ((Gᶜ.degree v : ℚ) + 1) = ∑ v : V, (1 : ℚ) / ((Fintype.card V : ℚ) - (G.degree v : ℚ)) := by
-- proof
  congr 1
  ext v
  congr 1
  have h := G.degree_compl v
  have hlt := G.degree_lt_card_verts v
  have hle : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt hlt
  rw [h]
  have h3 : (↑(Fintype.card V - 1 - G.degree v) : ℚ) = (Fintype.card V : ℚ) - 1 - (G.degree v : ℚ) := by
    rw [Nat.cast_sub hle, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by omega))]
    simp [Nat.cast_one]
  linarith

/--
[caro_wei_clique](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter2/IndependentSets.lean)
-/
@[path]
private lemma caro_wei_clique
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  ∃ C : Finset V, G.IsClique (↑C : Set V) ∧ ∑ v : V, (1 : ℚ) / ((Fintype.card V : ℚ) - (G.degree v : ℚ)) ≤ ↑C.card := by
-- proof
  obtain ⟨I, hI_indep, hI_bound⟩ := caro_wei (G := Gᶜ)
  refine ⟨I, ?_, ?_⟩
  · exact G.isIndepSet_compl.mp hI_indep
  · rwa [← sum_compl_deg_eq (G := G)]


-- created on 2026-10-23
-- updated on 2027-01-01
