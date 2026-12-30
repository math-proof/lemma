module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Matrix
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[isHermitian_iff_transpose_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
@[path]
private lemma main
  [Fintype n]
  [DecidableEq n]
  (M : Matrix n n ℝ) :
-- imply
  M.IsHermitian ↔ Mᵀ = M := by
-- proof
  unfold Matrix.IsHermitian
  rw [conjTranspose_eq_transpose_of_trivial]


/--
[isHermitian_iff_transpose_eq](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
public abbrev SymmetricMatrixProperties.isHermitian_iff_transpose_eq := @_root_.main



/--
[eigenvectors_orthogonal_of_ne_eigenvalues](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
@[path]
private lemma eigenvectors_orthogonal_of_ne_eigenvalues_path
  [Fintype n]
  [DecidableEq n]
  {M : Matrix n n ℝ}
  {v w : n → ℝ}
  {μ₁ μ₂ : ℝ}
-- given
  (hM : M.IsHermitian)
  (hμ : μ₁ ≠ μ₂)
  (hv : M.mulVec v = μ₁ • v)
  (hw : M.mulVec w = μ₂ • w) :
-- imply
  dotProduct v w = 0 := by
-- proof
  have hsym : Mᵀ = M := (main M).mp hM
  have symm_dot : dotProduct (M *ᵥ v) w = dotProduct v (M *ᵥ w) := by
    rw [dotProduct_comm (M *ᵥ v) w, dotProduct_mulVec]
    have hvecmul : w ᵥ* M = M *ᵥ w := by
      conv_lhs => rw [← hsym]
      exact vecMul_transpose M w
    rw [hvecmul, dotProduct_comm]
  have h1 : dotProduct (M *ᵥ v) w = μ₁ * dotProduct v w := by
    rw [hv, smul_dotProduct, smul_eq_mul]
  have h2 : dotProduct v (M *ᵥ w) = μ₂ * dotProduct v w := by
    rw [hw, dotProduct_smul, smul_eq_mul]
  have key : μ₁ * dotProduct v w = μ₂ * dotProduct v w := by linarith
  have h := sub_eq_zero.mpr key
  rw [← sub_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hμ)


/--
[eigenvectors_orthogonal_of_ne_eigenvalues](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
public abbrev SymmetricMatrixProperties.eigenvectors_orthogonal_of_ne_eigenvalues := @_root_.eigenvectors_orthogonal_of_ne_eigenvalues_path



/--
[eigenvector_linear_combination](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
@[path]
private lemma eigenvector_linear_combination_path
  [Fintype n]
  [DecidableEq n]
  {M : Matrix n n ℝ}
  {v w : n → ℝ}
  {μ : ℝ}
  (hv : M.mulVec v = μ • v)
  (hw : M.mulVec w = μ • w)
  (a b : ℝ) :
-- imply
  M.mulVec (a • v + b • w) = μ • (a • v + b • w) := by
-- proof
  rw [mulVec_add, mulVec_smul, mulVec_smul, hv, hw, smul_add, smul_comm μ a, smul_comm μ b]


/--
[eigenvector_linear_combination](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
public abbrev SymmetricMatrixProperties.eigenvector_linear_combination := @_root_.eigenvector_linear_combination_path



/--
[exists_orthonormalBasis_eigenvectors](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
@[path]
private lemma exists_orthonormalBasis_eigenvectors_path
  [Fintype n]
  [DecidableEq n]
  (M : Matrix n n ℝ)
-- given
  (hM : M.IsHermitian) :
-- imply
  ∃ (v : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (eigvals : n → ℝ), ∀ j, M.mulVec (v j) = eigvals j • (v j) :=
-- proof
  ⟨hM.eigenvectorBasis, hM.eigenvalues, hM.mulVec_eigenvectorBasis⟩


/--
[exists_orthonormalBasis_eigenvectors](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
public abbrev SymmetricMatrixProperties.exists_orthonormalBasis_eigenvectors := @_root_.exists_orthonormalBasis_eigenvectors_path



/--
[eq_eigenvectorUnitary_mul_diagonal_mul_transpose](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
@[path]
private lemma eq_eigenvectorUnitary_mul_diagonal_mul_transpose_path
  [Fintype n]
  [DecidableEq n]
  (M : Matrix n n ℝ)
-- given
  (hM : M.IsHermitian) :
-- imply
  M = (↑hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hM.eigenvalues * (↑hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
-- proof
  have h := hM.spectral_theorem
  simp only [Unitary.conjStarAlgAut_apply] at h
  have hstar : (star (↑hM.eigenvectorUnitary : Matrix n n ℝ)) =
    (↑hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hdiag : diagonal (RCLike.ofReal ∘ hM.eigenvalues) = diagonal hM.eigenvalues := by
    congr 1
  rwa [hstar, hdiag] at h


/--
[eq_eigenvectorUnitary_mul_diagonal_mul_transpose](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
public abbrev SymmetricMatrixProperties.eq_eigenvectorUnitary_mul_diagonal_mul_transpose := @_root_.eq_eigenvectorUnitary_mul_diagonal_mul_transpose_path



/--
[proposition2_symmetric_matrix](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/SymmetricMatrices.lean)
-/
@[path]
private lemma proposition2_symmetric_matrix_path
  [Fintype n]
  [DecidableEq n]
  {M : Matrix n n ℝ}
-- given
  (hM : M.IsHermitian) :
-- imply
  (∀ {v w : n → ℝ} {μ₁ μ₂ : ℝ}, μ₁ ≠ μ₂ → M.mulVec v = μ₁ • v → M.mulVec w = μ₂ • w → dotProduct v w = 0) ∧ (∀ {v w : n → ℝ} {μ : ℝ}, M.mulVec v = μ • v → M.mulVec w = μ • w → ∀ a b : ℝ, M.mulVec (a • v + b • w) = μ • (a • v + b • w)) ∧ (∃ (v : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (eigvals : n → ℝ), ∀ j, M.mulVec (v j) = eigvals j • (v j)) ∧ (M = (↑hM.eigenvectorUnitary : Matrix n n ℝ) * Matrix.diagonal hM.eigenvalues * (↑hM.eigenvectorUnitary : Matrix n n ℝ)ᵀ) :=
-- proof
  ⟨fun hμ hv hw => eigenvectors_orthogonal_of_ne_eigenvalues_path hM hμ hv hw,
    fun hv hw a b => eigenvector_linear_combination_path hv hw a b,
    exists_orthonormalBasis_eigenvectors_path M hM,
    eq_eigenvectorUnitary_mul_diagonal_mul_transpose_path M hM⟩


-- created on 2026-10-23
-- updated on 2026-12-30