module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Abbrev.v1.Atlas.AnAlgorithmistsToolkit.code.LaplacianProperties
open Matrix SimpleGraph Finset BigOperators PSDMatrix LaplacianProperties
open scoped MatrixOrder
open Matrix SimpleGraph Finset BigOperators Polynomial
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isPSD_iff_eigenvalues_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma main
  [Fintype n]
  [DecidableEq n]
  {M : Matrix n n ℝ}
-- given
  (hM : M.IsHermitian) :
-- imply
  IsPSD M ↔ ∀ i, 0 ≤ hM.eigenvalues i := by
-- proof
  rw [show IsPSD M ↔ M.PosSemidef from Iff.rfl, hM.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  simp


/--
[isPSD_iff_eigenvalues_nonneg](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev PSDMatrix.isPSD_iff_eigenvalues_nonneg := @_root_.main


/--
[isPD_iff_eigenvalues_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma isPD_iff_eigenvalues_pos_path
  [Fintype n]
  [DecidableEq n]
  {M : Matrix n n ℝ}
-- given
  (hM : M.IsHermitian) :
-- imply
  IsPD M ↔ ∀ i, 0 < hM.eigenvalues i :=
-- proof
  hM.posDef_iff_eigenvalues_pos


/--
[isPD_iff_eigenvalues_pos](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev PSDMatrix.isPD_iff_eigenvalues_pos := @_root_.isPD_iff_eigenvalues_pos_path


/--
[isPSD_and_isPD_iff_eigenvalues](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma isPSD_and_isPD_iff_eigenvalues_path
  [Fintype n]
  [DecidableEq n]
  {M : Matrix n n ℝ}
-- given
  (hM : M.IsHermitian) :
-- imply
  (IsPSD M ↔ ∀ i, 0 ≤ hM.eigenvalues i) ∧ (IsPD M ↔ ∀ i, 0 < hM.eigenvalues i) :=
-- proof
  ⟨main hM, isPD_iff_eigenvalues_pos_path hM⟩
open scoped MatrixOrder


/--
[isPSD_and_isPD_iff_eigenvalues](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev PSDMatrix.isPSD_and_isPD_iff_eigenvalues := @_root_.isPSD_and_isPD_iff_eigenvalues_path


/--
[star_eq_transpose](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma star_eq_transpose_path
  [Fintype n]
  [DecidableEq n]
  {B : Matrix n n ℝ} :
-- imply
  star B = Bᵀ := by
-- proof
  ext i j; simp [star, Matrix.transpose]


/--
[star_eq_transpose](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev PSDMatrix.star_eq_transpose := @_root_.star_eq_transpose_path


/--
[conjTranspose_eq_transpose_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma conjTranspose_eq_transpose_real_path
  [Fintype n]
  [Fintype m]
  {B : Matrix m n ℝ} :
-- imply
  B.conjTranspose = Bᵀ := by
-- proof
  ext i j; simp [conjTranspose]


/--
[conjTranspose_eq_transpose_real](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev PSDMatrix.conjTranspose_eq_transpose_real := @_root_.conjTranspose_eq_transpose_real_path


/--
[isPSD_iff_exists_transpose_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma isPSD_iff_exists_transpose_mul_self_path
  [Fintype n]
  [DecidableEq n]
  {M : Matrix n n ℝ} :
-- imply
  IsPSD M ↔ ∃ B : Matrix n n ℝ, M = Bᵀ * B := by
-- proof
  constructor
  ·
    intro hM
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
    exact ⟨B, by rwa [star_eq_transpose_path] at hB⟩
  ·
    rintro ⟨B, rfl⟩
    rw [← conjTranspose_eq_transpose_real_path]
    exact posSemidef_conjTranspose_mul_self B
universe u_psd in


/--
[isPSD_iff_exists_transpose_mul_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev PSDMatrix.isPSD_iff_exists_transpose_mul_self := @_root_.isPSD_iff_exists_transpose_mul_self_path


/--
[isPSD_iff_exists_transpose_mul_self_rect](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma isPSD_iff_exists_transpose_mul_self_rect_path
  {n : Type u_psd}
  [Fintype n]
  [DecidableEq n]
  {M : Matrix n n ℝ} :
-- imply
  IsPSD M ↔ ∃ (k : Type u_psd) (_ : Fintype k) (B : Matrix k n ℝ), M = Bᵀ * B := by
-- proof
  constructor
  ·
    intro hM
    obtain ⟨B, hB⟩ := (isPSD_iff_exists_transpose_mul_self_path M).mp hM
    exact ⟨n, inferInstance, B, hB⟩
  ·
    rintro ⟨k, fk, B, rfl⟩
    rw [← conjTranspose_eq_transpose_real_path]
    exact posSemidef_conjTranspose_mul_self B
open Matrix SimpleGraph Finset BigOperators
open Matrix SimpleGraph Finset BigOperators


/--
[isPSD_iff_exists_transpose_mul_self_rect](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev PSDMatrix.isPSD_iff_exists_transpose_mul_self_rect := @_root_.isPSD_iff_exists_transpose_mul_self_rect_path


/--
[eq_of_adj_of_mulVec_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma eq_of_adj_of_mulVec_eq_zero_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  {x : V → ℝ}
  {i j : V}
-- given
  (hx : (G.lapMatrix ℝ).mulVec x = 0)
  (hadj : G.Adj i j) :
-- imply
  x i = x j := by
-- proof
  have hdot : x ⬝ᵥ ((G.lapMatrix ℝ).mulVec x) = 0 := by
    rw [hx]; simp [dotProduct]
  have hqf := lapMatrix_toLinearMap₂' ℝ G x
  rw [toLinearMap₂'_apply'] at hqf
  rw [hdot] at hqf
  have hsum_zero : (∑ a : V, ∑ b : V, if G.Adj a b then (x a - x b) ^ 2 else 0) = (0 : ℝ) := by
    linarith
  have hinner_nonneg : ∀ a ∈ Finset.univ,
    (0 : ℝ) ≤ ∑ b : V, if G.Adj a b then (x a - x b) ^ 2 else 0 := by
    intro a _; exact Finset.sum_nonneg (fun b _ => by split_ifs <;> positivity)
  have hi_zero :=
    ((Finset.sum_eq_zero_iff_of_nonneg hinner_nonneg).mp hsum_zero) i (mem_univ i)
  have hterm_nonneg : ∀ b ∈ Finset.univ,
    (0 : ℝ) ≤ if G.Adj i b then (x i - x b) ^ 2 else 0 := by
    intro b _; split_ifs <;> positivity
  have hj :=
    ((Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hi_zero) j (mem_univ j)
  simp only [hadj, ite_true] at hj
  nlinarith [sq_nonneg (x i - x j)]


/--
[eq_of_adj_of_mulVec_eq_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.eq_of_adj_of_mulVec_eq_zero := @_root_.eq_of_adj_of_mulVec_eq_zero_path


/--
[eq_const_of_adj_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma eq_const_of_adj_eq_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  {x : V → ℝ}
  {v₀ w : V}
-- given
  (hconn : G.Connected)
  (hadj_eq : ∀ i j : V, G.Adj i j → x i = x j) :
-- imply
  x w = x v₀ := by
-- proof
  have hreach := hconn.preconnected v₀ w
  rw [reachable_eq_reflTransGen] at hreach
  induction hreach with
  | refl => rfl
  | tail _ hadj ih => exact (hadj_eq _ _ hadj).symm ▸ ih


/--
[eq_const_of_adj_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.eq_const_of_adj_eq := @_root_.eq_const_of_adj_eq_path


/--
[ker_lapMatrix_eq_span_ones](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma ker_lapMatrix_eq_span_ones_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
-- given
  (hconn : G.Connected) :
-- imply
  LinearMap.ker (G.lapMatrix ℝ).mulVecLin = Submodule.span ℝ {fun _ : V => (1 : ℝ)} := by
-- proof
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_span_singleton]
  constructor
  ·
    intro hx
    obtain ⟨v₀⟩ := hconn.nonempty
    have hadj_eq := eq_of_adj_of_mulVec_eq_zero_path G x hx
    have hconst := eq_const_of_adj_eq_path G hconn x hadj_eq v₀
    exact ⟨x v₀, by
      ext w
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      exact (hconst w).symm⟩
  ·
    rintro ⟨c, rfl⟩
    rw [mulVec_smul, lapMatrix_mulVec_const_eq_zero]
    exact smul_zero c
open Matrix SimpleGraph Finset BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
section EdgeUnion
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]

end LaplacianProperties


/--
[ker_lapMatrix_eq_span_ones](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.ker_lapMatrix_eq_span_ones := @_root_.ker_lapMatrix_eq_span_ones_path


/--
[adjMatrix_sup_of_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma adjMatrix_sup_of_disjoint_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G H : SimpleGraph V}
  [DecidableRel G.Adj]
  [DecidableRel H.Adj]
-- given
  (hd : Disjoint G H) :
-- imply
  (G ⊔ H).adjMatrix ℝ = G.adjMatrix ℝ + H.adjMatrix ℝ := by
-- proof
  classical
  ext i j
  simp only [SimpleGraph.adjMatrix_apply, Matrix.add_apply, sup_adj]
  have hne : ¬(G.Adj i j ∧ H.Adj i j) := by
    intro ⟨hG, hH⟩
    have hinf : G ⊓ H = ⊥ := disjoint_iff.mp hd
    have := (inf_adj G H i j).mpr ⟨hG, hH⟩
    rw [hinf] at this
    exact (bot_adj i j).mp this
  by_cases hG : G.Adj i j <;> by_cases hH : H.Adj i j <;> simp_all


/--
[adjMatrix_sup_of_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.LaplacianProperties.adjMatrix_sup_of_disjoint := @_root_.adjMatrix_sup_of_disjoint_path


/--
[degree_sup_of_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma degree_sup_of_disjoint_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G H : SimpleGraph V}
  [DecidableRel G.Adj]
  [DecidableRel H.Adj]
  {v : V}
-- given
  (hd : Disjoint G H) :
-- imply
  (G ⊔ H).degree v = G.degree v + H.degree v := by
-- proof
  classical
  have hinf : G ⊓ H = ⊥ := disjoint_iff.mp hd
  simp only [SimpleGraph.degree]
  have hdisjoint : Disjoint (G.neighborFinset v) (H.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [SimpleGraph.mem_neighborFinset] at hw1 hw2
    have := (inf_adj G H v w).mpr ⟨hw1, hw2⟩
    rw [hinf] at this
    exact (bot_adj v w).mp this
  have heq : (G ⊔ H).neighborFinset v = G.neighborFinset v ∪ H.neighborFinset v := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, sup_adj]
  rw [heq]
  exact Finset.card_union_of_disjoint hdisjoint


/--
[degree_sup_of_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.LaplacianProperties.degree_sup_of_disjoint := @_root_.degree_sup_of_disjoint_path


/--
[degMatrix_sup_of_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma degMatrix_sup_of_disjoint_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G H : SimpleGraph V}
  [DecidableRel G.Adj]
  [DecidableRel H.Adj]
-- given
  (hd : Disjoint G H) :
-- imply
  (G ⊔ H).degMatrix ℝ = G.degMatrix ℝ + H.degMatrix ℝ := by
-- proof
  classical
  ext i j
  simp only [SimpleGraph.degMatrix, Matrix.diagonal_apply, Matrix.add_apply]
  split_ifs with h
  · subst h
    push_cast [degree_sup_of_disjoint_path G H hd i]
    ring
  · simp


/--
[degMatrix_sup_of_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.LaplacianProperties.degMatrix_sup_of_disjoint := @_root_.degMatrix_sup_of_disjoint_path


/--
[lapMatrix_sup_of_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma lapMatrix_sup_of_disjoint_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G H : SimpleGraph V}
  [DecidableRel G.Adj]
  [DecidableRel H.Adj]
-- given
  (hd : Disjoint G H) :
-- imply
  (G ⊔ H).lapMatrix ℝ = G.lapMatrix ℝ + H.lapMatrix ℝ := by
-- proof
  classical
  simp only [SimpleGraph.lapMatrix]
  rw [degMatrix_sup_of_disjoint_path G H hd, adjMatrix_sup_of_disjoint_path G H hd]
  abel


/--
[lapMatrix_sup_of_disjoint](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.LaplacianProperties.lapMatrix_sup_of_disjoint := @_root_.lapMatrix_sup_of_disjoint_path


/--
[not_adj_of_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma not_adj_of_degree_zero_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  {v : V}
  {j : V}
-- given
  (hdeg : G.degree v = 0) :
-- imply
  ¬G.Adj v j := by
-- proof
  intro hadj
  have hmem := (G.mem_neighborFinset v j).mpr hadj
  rw [SimpleGraph.degree, Finset.card_eq_zero] at hdeg
  simp [hdeg] at hmem


/--
[not_adj_of_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.LaplacianProperties.not_adj_of_degree_zero := @_root_.not_adj_of_degree_zero_path


/--
[lapMatrix_row_eq_zero_of_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma lapMatrix_row_eq_zero_of_degree_zero_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  {v : V}
  {j : V}
-- given
  (hdeg : G.degree v = 0) :
-- imply
  G.lapMatrix ℝ v j = 0 := by
-- proof
  by_cases hvj : v = j
  · subst hvj
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal,
      SimpleGraph.adjMatrix_apply, hdeg]
  · have hnadj : ¬G.Adj v j := not_adj_of_degree_zero_path G hdeg j
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal, hvj,
      SimpleGraph.adjMatrix_apply, hnadj]


/--
[lapMatrix_row_eq_zero_of_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.LaplacianProperties.lapMatrix_row_eq_zero_of_degree_zero := @_root_.lapMatrix_row_eq_zero_of_degree_zero_path


/--
[lapMatrix_col_eq_zero_of_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma lapMatrix_col_eq_zero_of_degree_zero_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  {v : V}
  {j : V}
-- given
  (hdeg : G.degree v = 0) :
-- imply
  G.lapMatrix ℝ j v = 0 := by
-- proof
  have hsymm : (G.lapMatrix ℝ).IsSymm := SimpleGraph.isSymm_lapMatrix ℝ G
  rw [hsymm.apply v j]
  exact lapMatrix_row_eq_zero_of_degree_zero_path G hdeg j


/--
[lapMatrix_col_eq_zero_of_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.LaplacianProperties.lapMatrix_col_eq_zero_of_degree_zero := @_root_.lapMatrix_col_eq_zero_of_degree_zero_path


/--
[lapMatrix_eq_zero_of_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma lapMatrix_eq_zero_of_degree_zero_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  {v : V}
  {j : V}
-- given
  (hdeg : G.degree v = 0) :
-- imply
  G.lapMatrix ℝ v j = 0 ∧ G.lapMatrix ℝ j v = 0 :=
-- proof
  ⟨lapMatrix_row_eq_zero_of_degree_zero_path G hdeg j, lapMatrix_col_eq_zero_of_degree_zero_path G hdeg j⟩


/--
[lapMatrix_eq_zero_of_degree_zero](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
public abbrev LaplacianProperties.LaplacianProperties.LaplacianProperties.lapMatrix_eq_zero_of_degree_zero := @_root_.lapMatrix_eq_zero_of_degree_zero_path


/--
[dim_ker_lapMatrix_eq_card_connectedComponent](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/LaplacianProperties.lean)
-/
@[path]
private lemma dim_ker_lapMatrix_eq_card_connectedComponent_path
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj]
  [Fintype V]
  [DecidableEq V]
  {G : SimpleGraph V}
  [DecidableRel G.Adj] :
-- imply
  Module.finrank ℝ (LinearMap.ker (G.lapMatrix ℝ).mulVecLin) = Fintype.card G.ConnectedComponent := by
-- proof
  have h : (G.lapMatrix ℝ).mulVecLin = (G.lapMatrix ℝ).toLin' := by
    ext x; simp [Matrix.toLin'_apply']
  rwa [h]
open Matrix SimpleGraph Finset BigOperators Polynomial
open Matrix SimpleGraph Finset BigOperators
open Matrix SimpleGraph Finset BigOperators


-- created on 2026-10-23
-- updated on 2026-12-30