module
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.CombinatorialOptimization.code.MinCut.ContractionAlgorithm
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option linter.dupNamespace false
open Finset MinCut


/--
[Multigraph.cutValue_singleton](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma main
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {v : V} :
-- imply
  G.cutValue {v} = G.degree v := by
-- proof
  simp only [Multigraph.cutValue, Multigraph.degree, Finset.sum_singleton]
  have h_compl : ({v} : Finset V)ᶜ = Finset.univ.erase v := by ext u; simp
  rw [h_compl]
  have := Finset.sum_erase_add Finset.univ (fun u => G.edgeMult v u) (Finset.mem_univ v)
  linarith [G.no_loops v]

/--
[Multigraph.degree_ge_minCut](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma degree_ge_min_cut_aux
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
  {v : V}
-- given
  (h : G.IsMinCut S)
  (h₀ : Fintype.card V ≥ 2) :
-- imply
  G.cutValue S ≤ G.degree v := by
-- proof
  rw [← main (G := G) (v := v)]
  refine h.2.2 {v} (Finset.singleton_nonempty v) ?_
  intro h
  have hcard : Fintype.card V = 1 := by
    simpa only [Finset.card_univ, Finset.card_singleton] using (congrArg Finset.card h).symm
  rw [hcard] at h₀
  norm_num at h₀

/--
[Multigraph.sum_degrees_ge_card_mul_minCut](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma sum_degrees_ge_card_mul_min_cut_aux
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
-- given
  (h : G.IsMinCut S)
  (h₀ : Fintype.card V ≥ 2) :
-- imply
  Fintype.card V * G.cutValue S ≤ ∑ v : V, G.degree v := by
-- proof
  calc
    _ = ∑ _ : V, G.cutValue S := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ ∑ v : V, G.degree v :=
      Finset.sum_le_sum (fun v _ => degree_ge_min_cut_aux (v := v) h h₀)

/--
[Multigraph.mincut_edge_fraction_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma mincut_edge_fraction_le_aux
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
-- given
  (h : G.IsMinCut S)
  (h₀ : Fintype.card V ≥ 2)
  (h₁ : ∑ v : V, G.degree v > 0) :
-- imply
  (G.cutValue S : ℝ) / ((∑ v : V, G.degree v : ℝ) / 2) ≤ 2 / (Fintype.card V : ℝ) := by
-- proof
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  have hE_pos : (0 : ℝ) < (∑ v : V, (G.degree v : ℝ)) / 2 := by
    have : (0 : ℝ) < (∑ v : V, G.degree v : ℝ) := by exact_mod_cast h₁
    linarith
  rw [div_le_div_iff₀ hE_pos hn_pos]
  have h_bound := sum_degrees_ge_card_mul_min_cut_aux h h₀
  have h_cast := @Nat.cast_le ℝ _ |>.mpr h_bound
  push_cast at h_cast ⊢
  linarith

/--
[prod_range_sub_cast_eq_descFactorial](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma prod_range_sub_cast_eq_desc_factorial_aux
  [Fintype V]
  [DecidableEq V]
  {n m : ℕ}
-- given
  (h : m ≤ n) :
-- imply
  ∏ i < m, ((n : ℝ) - ↑i) = ↑(n.descFactorial m) := by
-- proof
  rw [Nat.Iio_eq_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (le_trans (Nat.le_of_lt hi) h)]

/--
[contraction_survival_product_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma contraction_survival_product_eq_aux
  [Fintype V]
  [DecidableEq V]
  {n : ℕ}
-- given
  (h : n ≥ 2) :
-- imply
  ∏ i < n - 2, ((n : ℝ) - ↑i - 2) / ((n : ℝ) - ↑i) =
    2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
-- proof
  rw [Finset.prod_div_distrib]
  have hnum : ∀ i < n - 2, ((n : ℝ) - ↑i - 2) = ((n - 2 : ℕ) : ℝ) - ↑i := by
    intro i hi
    push_cast [Nat.cast_sub h]
    ring
  rw [Finset.prod_congr rfl (fun i hi => hnum i (Finset.mem_Iio.mp hi))]
  rw [prod_range_sub_cast_eq_desc_factorial_aux (V := V) (n := n - 2) (m := n - 2) (le_refl _)]
  rw [Nat.descFactorial_self]
  rw [prod_range_sub_cast_eq_desc_factorial_aux (V := V) (n := n) (m := n - 2) (by omega)]
  rw [Nat.descFactorial_eq_div (by omega : n - 2 ≤ n)]
  rw [show n - (n - 2) = 2 by omega]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial (by omega : 2 ≤ n)) (by positivity)]
  norm_num
  rw [div_div_eq_mul_div, mul_comm]
  have key : (↑n.factorial : ℝ) = ↑n * (↑n - 1) * ↑(n - 2).factorial := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [show m + 2 - 2 = m by omega]
    have hfact : Nat.factorial (m + 2) = (m + 2) * (m + 1) * Nat.factorial m := by
      rw [Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [hfact]
    push_cast
    ring
  rw [key]
  field_simp

/--
[contraction_survival_product_one_sub](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma contraction_survival_product_one_sub_aux
  [Fintype V]
  [DecidableEq V]
  {n : ℕ}
-- given
  (h : n ≥ 2) :
-- imply
  ∏ i < n - 2, (1 - 2 / ((n : ℝ) - ↑i)) = 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
-- proof
  have hfac : ∀ i < n - 2,
    1 - 2 / ((n : ℝ) - ↑i) = ((n : ℝ) - ↑i - 2) / ((n : ℝ) - ↑i) := by
    intro i hi
    have hni : (0 : ℝ) < (n : ℝ) - ↑i := by
      have : (i : ℝ) < ↑n := by exact_mod_cast show i < n by omega
      linarith
    rw [sub_div, div_self (ne_of_gt hni)]
  rw [Finset.prod_congr rfl (fun i hi => hfac i (Finset.mem_Iio.mp hi))]
  exact contraction_survival_product_eq_aux (V := V) h

/--
[Multigraph.contractionSurvivalProb_ge_prod](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma contraction_survival_prob_ge_prod_aux
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
-- given
  (h : G.IsMinCut S)
  (h₀ : Fintype.card V ≥ 2) :
-- imply
  G.contractionSurvivalProb S ≥
    ∏ i < Fintype.card V - 2, (1 - 2 / ((Fintype.card V : ℝ) - ↑i)) := by
-- proof
  unfold Multigraph.contractionSurvivalProb
  set n := Fintype.card V
  set c := 1 - (G.cutValue S : ℝ) / ((∑ v : V, G.degree v : ℝ) / 2)
  have hc_bound : c ≥ 1 - 2 / (n : ℝ) := by
    if h₁ : (0 : ℕ) < ∑ v : V, G.degree v then
      have h_frac := mincut_edge_fraction_le_aux h h₀ h₁
      show 1 - 2 / (↑n : ℝ) ≤ c
      show 1 - 2 / (↑n : ℝ) ≤ 1 - (G.cutValue S : ℝ) / ((∑ v : V, G.degree v : ℝ) / 2)
      linarith
    else
      push Not at h₁
      have hE0 : (∑ v : V, G.degree v : ℕ) = 0 := Nat.eq_zero_of_le_zero h₁
      show 1 - 2 / (↑n : ℝ) ≤ c
      show 1 - 2 / (↑n : ℝ) ≤ 1 - (G.cutValue S : ℝ) / ((∑ v : V, G.degree v : ℝ) / 2)
      have h_sum_zero : (∑ v : V, (G.degree v : ℝ)) = 0 := by exact_mod_cast hE0
      simp only [h_sum_zero, zero_div, div_zero, sub_zero]
      have : (2 : ℝ) / (↑n : ℝ) ≥ 0 := by positivity
      linarith
  have h_base_nonneg : (0 : ℝ) ≤ 1 - 2 / (n : ℝ) := by
    rw [sub_nonneg, div_le_one (by positivity : (0 : ℝ) < ↑n)]
    exact_mod_cast h₀
  have h_pow : (1 - 2 / (↑n : ℝ)) ^ (n - 2) ≤ c ^ (n - 2) :=
    pow_le_pow_left₀ h_base_nonneg hc_bound.le (n - 2)
  have h_prod : (1 - 2 / (n : ℝ)) ^ (n - 2) =
    ∏ _ < n - 2, (1 - 2 / (n : ℝ)) := by
    simp [Finset.prod_const]
  have h_prod_le : ∏ i < n - 2, (1 - 2 / ((n : ℝ) - ↑i)) ≤
      (1 - 2 / (n : ℝ)) ^ (n - 2) := by
    rw [h_prod]
    apply Finset.prod_le_prod₀
    ·
      intro i hi
      have h1 : i < n - 2 := Finset.mem_Iio.mp hi
      have hni : (2 : ℝ) < (n : ℝ) - ↑i := by
        have : (i : ℝ) < (n : ℝ) - 2 := by exact_mod_cast h1
        linarith
      rw [sub_nonneg, div_le_one (by linarith)]
      linarith
    ·
      intro i hi
      have h1 : i < n - 2 := Finset.mem_Iio.mp hi
      have hni : (0 : ℝ) < (n : ℝ) - ↑i := by
        have h2 : i < n := by omega
        have : (i : ℝ) < (n : ℝ) := by exact_mod_cast h2
        linarith
      have h_le : (2 : ℝ) / (n : ℝ) ≤ 2 / ((n : ℝ) - ↑i) := by
        apply div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hni
        have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
        linarith
      linarith
  linarith

/--
[contraction_algorithm_success_prob](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/MinCut/ContractionAlgorithm.lean)
-/
@[path]
private lemma contraction_algorithm_success_prob_aux
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
-- given
  (h : G.IsMinCut S)
  (h₀ : Fintype.card V ≥ 2) :
-- imply
  G.contractionSurvivalProb S ≥
    2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
-- proof
  have h_decomp := contraction_survival_prob_ge_prod_aux h h₀
  rwa [contraction_survival_product_one_sub_aux (V := V) (n := Fintype.card V) h₀] at h_decomp


public abbrev MinCut.Multigraph.cutValue_singleton
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {v : V} :
  G.cutValue {v} = G.degree v :=
  main

public abbrev MinCut.Multigraph.degree_ge_minCut
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
  {v : V}
  (hS : G.IsMinCut S)
  (hV : 2 ≤ Fintype.card V) :
  G.cutValue S ≤ G.degree v :=
  degree_ge_min_cut_aux hS hV

public abbrev MinCut.Multigraph.sum_degrees_ge_card_mul_minCut
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
  (hS : G.IsMinCut S)
  (hV : 2 ≤ Fintype.card V) :
  Fintype.card V * G.cutValue S ≤ ∑ v : V, G.degree v :=
  sum_degrees_ge_card_mul_min_cut_aux hS hV

public abbrev MinCut.Multigraph.mincut_edge_fraction_le
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
  (hS : G.IsMinCut S)
  (hV : 2 ≤ Fintype.card V)
  (hE : 0 < ∑ v : V, G.degree v) :
  (G.cutValue S : ℝ) / ((∑ v : V, G.degree v : ℝ) / 2) ≤ 2 / (Fintype.card V : ℝ) :=
  mincut_edge_fraction_le_aux hS hV hE

public abbrev MinCut.prod_range_sub_cast_eq_descFactorial
  [Fintype V]
  [DecidableEq V]
  {n m : ℕ}
  (h : m ≤ n) :
  ∏ i ∈ (Finset.range m : Finset ℕ), ((n : ℝ) - ↑i) = ↑(n.descFactorial m) := by
  simpa only [Nat.Iio_eq_range] using prod_range_sub_cast_eq_desc_factorial_aux (V := V) h

public abbrev MinCut.contraction_survival_product_eq
  [Fintype V]
  [DecidableEq V]
  {n : ℕ}
  (hn : 2 ≤ n) :
  ∏ i ∈ (Finset.range (n - 2) : Finset ℕ), ((n : ℝ) - ↑i - 2) / ((n : ℝ) - ↑i) =
    2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  simpa only [Nat.Iio_eq_range] using contraction_survival_product_eq_aux (V := V) hn

public abbrev MinCut.contraction_survival_product_one_sub
  [Fintype V]
  [DecidableEq V]
  {n : ℕ}
  (hn : 2 ≤ n) :
  ∏ i ∈ (Finset.range (n - 2) : Finset ℕ), (1 - 2 / ((n : ℝ) - ↑i)) =
    2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  simpa only [Nat.Iio_eq_range] using contraction_survival_product_one_sub_aux (V := V) hn

public abbrev MinCut.Multigraph.contractionSurvivalProb_ge_prod
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
  (hS : G.IsMinCut S)
  (hV : 2 ≤ Fintype.card V) :
  G.contractionSurvivalProb S ≥
    ∏ i ∈ (Finset.range (Fintype.card V - 2) : Finset ℕ),
      (1 - 2 / ((Fintype.card V : ℝ) - ↑i)) := by
  simpa only [Nat.Iio_eq_range] using contraction_survival_prob_ge_prod_aux hS hV

public abbrev MinCut.contraction_algorithm_success_prob
  [Fintype V]
  [DecidableEq V]
  {G : Multigraph V}
  {S : Finset V}
  (hS : G.IsMinCut S)
  (hV : 2 ≤ Fintype.card V) :
  G.contractionSurvivalProb S ≥ 2 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) :=
  contraction_algorithm_success_prob_aux hS hV


-- created on 2026-10-23
-- updated on 2026-12-17
