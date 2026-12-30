module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.CompleteGraphSpectrum
open CompleteGraphSpectrum
open Matrix SimpleGraph Finset BigOperators Module
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lapMatrix_completeGraph_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {i j : Fin n} :
-- imply
  ((completeGraph (Fin n)).lapMatrix ℝ) i j = if i = j then (n : ℝ) - 1 else -1 := by
-- proof
  have hn : 1 ≤ n := by have := i.is_lt; omega
  by_cases h : i = j
  · subst h
    simp only [lapMatrix, degMatrix, sub_apply, diagonal_apply]
    have hirr : ¬ (completeGraph (Fin n)).Adj i i := SimpleGraph.irrefl _
    simp only [adjMatrix_apply, hirr, if_false, sub_zero]
    rw [complete_graph_degree, Fintype.card_fin]
    push_cast [Nat.cast_sub hn]; ring
  · simp only [if_neg h]
    simp only [lapMatrix, degMatrix, sub_apply, diagonal_apply, if_neg h, zero_sub]
    have hadj : (completeGraph (Fin n)).Adj i j := h
    simp [adjMatrix_apply, hadj]


/--
[lapMatrix_completeGraph_apply](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
public abbrev CompleteGraphSpectrum.lapMatrix_completeGraph_apply := @_root_.main


/--
[lapMatrix_completeGraph_mulVec](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
@[path]
private lemma lapMatrix_completeGraph_mulVec_path
  {n : ℕ}
  {v : Fin n → ℝ} :
-- imply
  ((completeGraph (Fin n)).lapMatrix ℝ).mulVec v = fun i => (n : ℝ) * v i - ∑ j, v j := by
-- proof
  ext i
  simp only [mulVec, dotProduct, main]
  conv_lhs =>
    arg 2; ext j
    rw [show (if i = j then (n : ℝ) - 1 else -1) * v j =
      (n : ℝ) * (if i = j then v j else 0) - v j by split_ifs <;> ring]
  simp only [Finset.sum_sub_distrib]
  congr 1
  simp [Finset.sum_ite_eq, Finset.mem_univ]


/--
[lapMatrix_completeGraph_mulVec](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
public abbrev CompleteGraphSpectrum.lapMatrix_completeGraph_mulVec := @_root_.lapMatrix_completeGraph_mulVec_path


/--
[eigenspace_n_eq_ker_sumFunctional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
@[path]
private lemma eigenspace_n_eq_ker_sumFunctional_path
  {n : ℕ} :
-- imply
  (completeGraphLapEnd n).eigenspace (n : ℝ) = LinearMap.ker (sumFunctional n) := by
-- proof
  ext v
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_ker]
  constructor
  · intro h
    by_cases hn : n = 0
    · subst hn; simp [sumFunctional]
    · have ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
      have := congr_fun h i
      simp only [completeGraphLapEnd, Matrix.toLin'_apply, lapMatrix_completeGraph_mulVec_path,
        Pi.smul_apply, smul_eq_mul] at this
      simp only [sumFunctional, LinearMap.coe_mk, AddHom.coe_mk]
      linarith
  · intro hv
    simp only [sumFunctional, LinearMap.coe_mk, AddHom.coe_mk] at hv
    ext i
    simp only [completeGraphLapEnd, Matrix.toLin'_apply, lapMatrix_completeGraph_mulVec_path,
      Pi.smul_apply, smul_eq_mul, hv, sub_zero]


/--
[eigenspace_n_eq_ker_sumFunctional](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
public abbrev CompleteGraphSpectrum.eigenspace_n_eq_ker_sumFunctional := @_root_.eigenspace_n_eq_ker_sumFunctional_path


/--
[eigenspace_zero_eq_span_ones](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
@[path]
private lemma eigenspace_zero_eq_span_ones_path
  {n : ℕ}
-- given
  (hn : 1 ≤ n) :
-- imply
  (completeGraphLapEnd n).eigenspace 0 = ℝ ∙ (fun _ : Fin n => (1 : ℝ)) := by
-- proof
  ext v
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  simp only [zero_smul]
  constructor
  · intro h
    have key : ∀ i : Fin n, (n : ℝ) * v i = ∑ j, v j := by
      intro i
      have := congr_fun h i
      simp only [completeGraphLapEnd, Matrix.toLin'_apply, lapMatrix_completeGraph_mulVec_path,
        Pi.zero_apply] at this
      linarith
    refine ⟨v ⟨0, by omega⟩, ?_⟩
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    have h0 := key ⟨0, by omega⟩
    have hi := key i
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_left_cancel₀ hn' (h0.trans hi.symm)
  · intro ⟨c, hc⟩
    rw [← hc]
    ext i
    simp only [completeGraphLapEnd, Matrix.toLin'_apply, lapMatrix_completeGraph_mulVec_path,
      Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_fin]
    ring


/--
[eigenspace_zero_eq_span_ones](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
public abbrev CompleteGraphSpectrum.eigenspace_zero_eq_span_ones := @_root_.eigenspace_zero_eq_span_ones_path


/--
[sumFunctional_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
@[path]
private lemma sumFunctional_surjective_path
  {n : ℕ}
-- given
  (hn : 1 ≤ n) :
-- imply
  Function.Surjective (sumFunctional n) := by
-- proof
  intro r
  exact ⟨fun i => if i = ⟨0, by omega⟩ then r else 0,
    by simp [sumFunctional, Finset.sum_ite_eq', Finset.mem_univ]⟩


/--
[sumFunctional_surjective](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
public abbrev CompleteGraphSpectrum.sumFunctional_surjective := @_root_.sumFunctional_surjective_path


/--
[finrank_eigenspace_n](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
@[path]
private lemma finrank_eigenspace_n_path
  {n : ℕ}
-- given
  (hn : 1 ≤ n) :
-- imply
  finrank ℝ ((completeGraphLapEnd n).eigenspace (n : ℝ)) = n - 1 := by
-- proof
  rw [eigenspace_n_eq_ker_sumFunctional_path]
  have hrn := LinearMap.finrank_range_add_finrank_ker (sumFunctional n)
  rw [Module.finrank_fin_fun] at hrn
  have hrange : LinearMap.range (sumFunctional n) = ⊤ :=
    LinearMap.range_eq_top.mpr (sumFunctional_surjective_path n hn)
  rw [hrange, finrank_top, finrank_self] at hrn
  omega


/--
[finrank_eigenspace_n](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
public abbrev CompleteGraphSpectrum.finrank_eigenspace_n := @_root_.finrank_eigenspace_n_path


/--
[finrank_eigenspace_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
@[path]
private lemma finrank_eigenspace_zero_path
  {n : ℕ}
-- given
  (hn : 1 ≤ n) :
-- imply
  finrank ℝ ((completeGraphLapEnd n).eigenspace 0) = 1 := by
-- proof
  rw [eigenspace_zero_eq_span_ones_path n hn]
  exact finrank_span_singleton (show (fun _ : Fin n => (1 : ℝ)) ≠ 0 by
    intro h; exact absurd (congr_fun h ⟨0, by omega⟩) one_ne_zero)


/--
[finrank_eigenspace_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
public abbrev CompleteGraphSpectrum.finrank_eigenspace_zero := @_root_.finrank_eigenspace_zero_path


/--
[lemma15_complete_graph_spectrum](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/CompleteGraphSpectrum.lean)
-/
@[path]
private lemma lemma15_complete_graph_spectrum_path
  {n : ℕ}
-- given
  (hn : 1 ≤ n) :
-- imply
  finrank ℝ ((completeGraphLapEnd n).eigenspace 0) = 1 ∧ (completeGraphLapEnd n).eigenspace 0 = ℝ ∙ (fun _ : Fin n => (1 : ℝ)) ∧ finrank ℝ ((completeGraphLapEnd n).eigenspace (n : ℝ)) = n - 1 ∧ (completeGraphLapEnd n).eigenspace (n : ℝ) = LinearMap.ker (sumFunctional n) :=
-- proof
  ⟨finrank_eigenspace_zero_path n hn,
    eigenspace_zero_eq_span_ones_path n hn,
    finrank_eigenspace_n_path n hn,
    eigenspace_n_eq_ker_sumFunctional_path n⟩


-- created on 2026-10-23
-- updated on 2026-12-30