module
public import Mathlib
public import Notation.Algebra.Power
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.GraphMatrices
public section
open Finset GraphMatrices Matrix SimpleGraph


namespace GraphMatrices

/--
[laplacian_mulVec_ones_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem laplacian_mulVec_ones_eq_zero
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  (G.lapMatrix ℝ).mulVec (fun _ => (1 : ℝ)) = 0 := by
-- proof
  ext v
  simp [SimpleGraph.lapMatrix_mulVec_apply']

end GraphMatrices

namespace GraphMatrices

/--
[laplacian_posSemidef](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem laplacian_posSemidef
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  PosSemidef (G.lapMatrix ℝ) :=
-- proof
  SimpleGraph.posSemidef_lapMatrix ℝ G

end GraphMatrices

namespace GraphMatrices

/--
[laplacian_proposition_6](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem laplacian_proposition_6
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] :
-- imply
  (G.lapMatrix ℝ).mulVec (fun _ => (1 : ℝ)) = 0 ∧ PosSemidef (G.lapMatrix ℝ) :=
-- proof
  ⟨laplacian_mulVec_ones_eq_zero, laplacian_posSemidef⟩

end GraphMatrices

namespace GraphMatrices

/--
[sum_incident_eq_degree](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem sum_incident_eq_degree
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
  {i : V} :
-- imply
  (∑ e : G.edgeSet, if i ∈ (e : Sym2 V) then (1 : ℝ) else 0) = (G.degree i : ℝ) := by
-- proof
  rw [Finset.sum_boole, Nat.cast_inj]
  rw [← SimpleGraph.card_incidenceSet_eq_degree, ← Fintype.card_subtype]
  apply Fintype.card_congr
  refine ⟨fun ⟨⟨e, he⟩, hm⟩ => ⟨e, he, hm⟩, fun ⟨e, he, hm⟩ => ⟨⟨e, he⟩, hm⟩, ?_, ?_⟩
  ·
    rintro ⟨⟨e, he⟩, hm⟩
    rfl
  ·
    rintro ⟨e, he, hm⟩
    rfl

end GraphMatrices

namespace GraphMatrices

/--
[lapMatrix_eq_transpose_mul_signedIncMatrix](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem lapMatrix_eq_transpose_mul_signedIncMatrix
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype G.edgeSet]
  {σ : EdgeOrientation G} :
-- imply
  G.lapMatrix ℝ = (signedIncidenceMatrix σ)ᵀ * signedIncidenceMatrix σ := by
-- proof
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedIncidenceMatrix]
  if hij : i = j then
    subst hij
    have hlap : G.lapMatrix ℝ i i = (G.degree i : ℝ) := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_eq,
        SimpleGraph.adjMatrix_apply]
    rw [hlap]
    have hconv : ∀ e : G.edgeSet,
      (if i = (σ.orient e).1 then (1 : ℝ) else if i = (σ.orient e).2 then -1 else 0) *
      (if i = (σ.orient e).1 then 1 else if i = (σ.orient e).2 then -1 else 0) =
      if i ∈ (e : Sym2 V) then 1 else 0 := by
      intro e
      have hmem : i ∈ (e : Sym2 V) ↔ i = (σ.orient e).1 ∨ i = (σ.orient e).2 := by
        simpa only [← σ.edge_eq e] using Sym2.mem_iff
      split_ifs with h1 h2 <;> simp_all
    simp_rw [hconv]
    exact (sum_incident_eq_degree (i := i)).symm
  else
    have hlap : G.lapMatrix ℝ i j = if G.Adj i j then -1 else 0 := by
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply, hij]
      split_ifs with h <;> ring
    rw [hlap]
    have hconv : ∀ e : G.edgeSet,
      (if i = (σ.orient e).1 then (1 : ℝ) else if i = (σ.orient e).2 then -1 else 0) *
      (if j = (σ.orient e).1 then 1 else if j = (σ.orient e).2 then -1 else 0) =
      if (e : Sym2 V) = s(i, j) then -1 else 0 := by
      intro e
      have hne : (σ.orient e).1 ≠ (σ.orient e).2 := by
        intro h
        have := σ.edge_eq e
        have he := e.prop
        rw [← this, SimpleGraph.mem_edgeSet, h] at he
        exact he.ne rfl
      have hcond : (e : Sym2 V) = s(i, j) ↔
        ((σ.orient e).1 = i ∧ (σ.orient e).2 = j) ∨
        ((σ.orient e).1 = j ∧ (σ.orient e).2 = i) := by
        simpa only [← σ.edge_eq e] using Sym2.eq_iff
      split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;> simp_all <;> tauto
    simp_rw [hconv]
    split_ifs with hadj
    ·
      have he : s(i, j) ∈ G.edgeSet := G.mem_edgeSet.mpr hadj
      rw [Finset.sum_eq_single ⟨s(i, j), he⟩]
      ·
        simp
      ·
        intro e _ hne
        simp only [ite_eq_right_iff, neg_eq_zero, one_ne_zero]
        intro heq
        exact absurd (Subtype.ext heq) hne
      ·
        intro h
        exact absurd (Finset.mem_univ _) h
    ·
      symm
      apply Finset.sum_eq_zero
      intro e _
      simp only [ite_eq_right_iff, neg_eq_zero, one_ne_zero]
      intro heq
      have : (e : Sym2 V) ∈ G.edgeSet := e.prop
      rw [heq, SimpleGraph.mem_edgeSet] at this
      exact absurd this hadj

end GraphMatrices

namespace GraphMatrices

/--
[double_sum_adj_eq_dart_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem double_sum_adj_eq_dart_sum
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : V → V → ℝ} :
-- imply
  (∑ i : V, ∑ j : V, if G.Adj i j then f i j else 0) = ∑ d : G.Dart, f d.toProd.1 d.toProd.2 := by
-- proof
  trans (∑ p : V × V, if G.Adj p.1 p.2 then f p.1 p.2 else 0)
  ·
    rw [← Finset.sum_product']
    rfl
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun (p : V × V) (hp : p ∈ Finset.univ.filter _) =>
    (⟨p, (Finset.mem_filter.mp hp).2⟩ : G.Dart))
  ·
    intro a ha
    exact Finset.mem_univ _
  ·
    intro a₁ ha₁ a₂ ha₂ heq
    exact congr_arg SimpleGraph.Dart.toProd heq
  ·
    intro d _
    refine ⟨d.toProd, by simp [Finset.mem_filter, d.adj], ?_⟩
    cases d
    rfl
  ·
    intro a ha
    rfl

end GraphMatrices

namespace GraphMatrices

/--
[dart_sum_eq_twice_edge_sum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem dart_sum_eq_twice_edge_sum
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : V → V → ℝ}
-- given
  (h : ∀ a b, f a b = f b a) :
-- imply
  ∑ d : G.Dart, f d.toProd.1 d.toProd.2 = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, fun a b => h a b⟩ e := by
-- proof
  have hfw : ∑ d : G.Dart, f d.toProd.1 d.toProd.2 =
    ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart => d.edge = e),
      f d.toProd.1 d.toProd.2 := by
    rw [← sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge)]
    intro d _
    exact mem_edgeFinset.mpr (SimpleGraph.Dart.edge_mem d)
  rw [hfw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  revert he
  refine Sym2.ind (fun a b he => ?_) e
  rw [mem_edgeFinset] at he
  set d : G.Dart := ⟨(a, b), he⟩
  have hfilt : (Finset.univ.filter (fun d' : G.Dart => d'.edge = s(a, b))) = {d, d.symm} :=
    d.edge_fiber
  rw [hfilt, Finset.sum_insert, Finset.sum_singleton]
  ·
    simp only [Sym2.lift_mk]
    change f a b + f b a = 2 * f a b
    rw [h b a]
    ring
  ·
    simpa only [Finset.mem_singleton] using d.symm_ne.symm

end GraphMatrices

namespace GraphMatrices

/--
[sum_adj_div_two_eq_sum_edges](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem sum_adj_div_two_eq_sum_edges
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {f : V → V → ℝ}
-- given
  (h : ∀ a b, f a b = f b a) :
-- imply
  (∑ i : V, ∑ j : V, if G.Adj i j then f i j else 0) / 2 = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, fun a b => h a b⟩ e := by
-- proof
  rw [double_sum_adj_eq_dart_sum (f := f), dart_sum_eq_twice_edge_sum (f := f) h]
  exact mul_div_cancel_left₀ _ two_ne_zero

end GraphMatrices

namespace GraphMatrices

/--
[lapMatrix_quadForm_eq_sum_edges](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem lapMatrix_quadForm_eq_sum_edges
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : V → ℝ} :
-- imply
  x ⬝ᵥ (G.lapMatrix ℝ).mulVec x = ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j => (x i - x j)², fun a b => by ring⟩ e := by
-- proof
  rw [← Matrix.toLinearMap₂'_apply' (T := ℝ)]
  rw [SimpleGraph.lapMatrix_toLinearMap₂' ℝ G x]
  exact sum_adj_div_two_eq_sum_edges (f := fun i j => (x i - x j)²) (fun a b => by ring)

end GraphMatrices

namespace GraphMatrices

/--
[lapMatrix_quadForm_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/GraphMatrices.lean)
-/
theorem lapMatrix_quadForm_nonneg
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]
  {x : V → ℝ} :
-- imply
  x ⬝ᵥ (G.lapMatrix ℝ).mulVec x ≥ 0 := by
-- proof
  rw [lapMatrix_quadForm_eq_sum_edges (x := x)]
  apply Finset.sum_nonneg
  intro e _
  exact Sym2.ind (fun a b => sq_nonneg _) e

end GraphMatrices


-- created on 2026-10-23
-- updated on 2026-12-29
