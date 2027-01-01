import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.CombinatorialOptimization.code.Polyhedra.BipartiteMatchingPolytope
import Lemma.Finset.Atlas.v1.CombinatorialOptimization.code.Polyhedra.BipartiteIncidenceTU
open SimpleGraph Finset Matrix BipartiteMatchingPolytope


/--
[constraintMatrix_TU_of_bipartite](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/BipartiteMatchingPolytope.lean)
-/
@[path]
private lemma main
  [Fintype V]
  [DecidableEq V]
  [DecidableEq (Sym2 V)]
  {G : SimpleGraph V} [DecidableRel G.Adj]
-- given
  (h_G : G.IsBipartite) :
-- imply
  ((incMatrix ℤ G).fromRows (-1 : Matrix (Sym2 V) (Sym2 V) ℤ)).IsTotallyUnimodular :=
-- proof
  SimpleGraph.constraintMatrix_isTotallyUnimodular_of_isBipartite h_G
private lemma matchingLPRelaxation_convex
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  Convex ℝ (matchingLPRelaxation G) := by
-- proof
  intro x h_x y h_y a b h_a h_b h_ab
  refine ⟨?_, ?_, ?_⟩
  ·
    intro e
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [mul_nonneg h_a (h_x.1 e), mul_nonneg h_b (h_y.1 e)]
  ·
    intro v
    calc
      _ = a * ∑ e ∈ G.incidenceFinset v, x e + b * ∑ e ∈ G.incidenceFinset v, y e := by
        simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ a * 1 + b * 1 := by
        gcongr
        · exact h_x.2.1 v
        · exact h_y.2.1 v
      _ = 1 := by linarith
  ·
    intro e h_e
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h_x.2.2 e h_e, h_y.2.2 e h_e]
private lemma matchingIndicators_subset_matchingLPRelaxation
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  matchingIndicators G ⊆ matchingLPRelaxation G := by
-- proof
  intro x h_x
  obtain ⟨M, h_M_sub, h_M_match, h_x_eq⟩ := h_x
  subst h_x_eq
  refine ⟨?_, ?_, ?_⟩
  ·
    intro e
    simp only
    split_ifs <;> linarith
  ·
    intro v
    simp only
    have h_sum : ∑ e ∈ G.incidenceFinset v, (if e ∈ M then (1 : ℝ) else 0) =
      ((G.incidenceFinset v).filter (· ∈ M)).card := by
      rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
      simp
    rw [h_sum]
    suffices h : ((G.incidenceFinset v).filter (· ∈ M)).card ≤ 1 by exact_mod_cast h
    by_contra h_gt
    push Not at h_gt
    obtain ⟨e₁, h_e₁, e₂, h_e₂, h_ne⟩ := Finset.one_lt_card.mp h_gt
    simp only [Finset.mem_filter, mem_incidenceFinset] at h_e₁ h_e₂
    exact h_ne (h_M_match e₁ h_e₁.2 e₂ h_e₂.2 v h_e₁.1.2 h_e₂.1.2)
  ·
    intro e h_e
    simp only
    have h_notin : e ∉ M := fun h_m => h_e (mem_edgeFinset.mpr (h_M_sub h_m))
    simp [h_notin]

/--
[convexHull_matchingIndicators_subset_matchingLPRelaxation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/CombinatorialOptimization/code/Polyhedra/BipartiteMatchingPolytope.lean)
-/
@[path]
private lemma convexHull_matchingIndicators_subset_matchingLPRelaxation
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  (convexHull ℝ) (matchingIndicators G) ⊆ matchingLPRelaxation G :=
-- proof
  convexHull_min matchingIndicators_subset_matchingLPRelaxation matchingLPRelaxation_convex


-- created on 2026-10-23
-- updated on 2027-01-01
