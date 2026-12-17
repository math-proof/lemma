module
public import Mathlib
public import Initialize.Tactic.Attr.Basic


/--
[simulDiag_invSqrt_sq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_invSqrt_sq
  (x : ℝ) (hx : 0 < x) :
  (√x)⁻¹ * x * (√x)⁻¹ = 1 := by
  have hsqrt : √x ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
  field_simp [hsqrt]
  exact (Real.sq_sqrt hx.le).symm

/--
[simulDiag_isSymm_congr](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_isSymm_congr
  {n : Type*} [Fintype n] {S : Matrix n n ℝ} (Q : Matrix n n ℝ)
  (hS : S.IsSymm) : (Q.transpose * S * Q).IsSymm := by
  simpa using (Matrix.isHermitian_conjTranspose_mul_mul (A := S) Q
    (Matrix.isHermitian_iff_isSymm.mpr hS)).isSymm

/--
[exists_isUnit_transpose_mul_mul_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
public abbrev Matrix.PosDef.exists_isUnit_transpose_mul_mul_eq_one
  {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef) :
  ∃ Q : Matrix n n ℝ, IsUnit Q ∧ Q.transpose * P * Q = 1 := by
  let U : Matrix.unitaryGroup n ℝ := hP.isHermitian.eigenvectorUnitary
  let d (i : n) : ℝ := (√(hP.isHermitian.eigenvalues i))⁻¹
  have hU : (U : Matrix n n ℝ).transpose * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self U
  have hspec : P = (U : Matrix n n ℝ) * Matrix.diagonal hP.isHermitian.eigenvalues * (U : Matrix n n ℝ).transpose := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hP.isHermitian.spectral_theorem
  refine ⟨(U : Matrix n n ℝ) * Matrix.diagonal d, ?_, ?_⟩
  ·
    refine Unitary.isUnit_coe.mul (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i => ?_))
    exact isUnit_iff_ne_zero.mpr <| inv_ne_zero <|
      ne_of_gt <| Real.sqrt_pos.2 <| hP.eigenvalues_pos i
  ·
    calc
      _ = ((U : Matrix n n ℝ) * Matrix.diagonal d).transpose * P * ((U : Matrix n n ℝ) * Matrix.diagonal d) := rfl
      _ = Matrix.diagonal d * ((U : Matrix n n ℝ).transpose * U) * Matrix.diagonal hP.isHermitian.eigenvalues * ((U : Matrix n n ℝ).transpose * U) * Matrix.diagonal d := by
        rw [Matrix.transpose_mul, Matrix.diagonal_transpose]
        conv_lhs =>
          lhs
          rhs
          rw [hspec]
        noncomm_ring
      _ = Matrix.diagonal d * Matrix.diagonal hP.isHermitian.eigenvalues * Matrix.diagonal d := by rw [hU]; simp
      _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        simpa [d] using congrArg Matrix.diagonal <|
          funext fun i =>
            MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_invSqrt_sq _
              (hP.eigenvalues_pos i)

/--
[simulDiag_isSymm_orthogonal_diagonalization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_isSymm_orthogonal_diagonalization
  {n : Type*} [Fintype n] [DecidableEq n] {M : Matrix n n ℝ}
  (hM : M.IsSymm) :
  ∃ W : Matrix n n ℝ,
    IsUnit W ∧ (W.transpose * M * W).IsDiag ∧ W.transpose * W = 1 := by
  let hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM
  let W : Matrix.unitaryGroup n ℝ := hH.eigenvectorUnitary
  have hdiag : (W : Matrix n n ℝ).transpose * M * W = Matrix.diagonal hH.eigenvalues := by
    simpa [W, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨W, Unitary.isUnit_coe, ?_, ?_⟩
  ·
    rw [hdiag]
    exact Matrix.isDiag_diagonal _
  · simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self W

/--
[simultaneous_diagonalization_posDef](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simultaneous_diagonalization_posDef
  [Fintype n] [DecidableEq n] {S P : Matrix n n ℝ}
-- given
  (hS : S.IsSymm)
  (hP : P.PosDef) :
-- imply
  ∃ C : Matrix n n ℝ,
    IsUnit C ∧ (C.transpose * S * C).IsDiag ∧ C.transpose * P * C = 1 := by
-- proof
  obtain ⟨Q, hQ, hQP⟩ := hP.exists_isUnit_transpose_mul_mul_eq_one
  obtain ⟨W, hW, hdiag, hWW⟩ :=
    MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_isSymm_orthogonal_diagonalization
      (MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_isSymm_congr Q hS)
  refine ⟨Q * W, hQ.mul hW, ?_, ?_⟩
  · simpa only [Matrix.transpose_mul, Matrix.mul_assoc] using hdiag
  ·
    calc
      _ = (Q * W).transpose * P * (Q * W) := rfl
      _ = W.transpose * (Q.transpose * P * Q) * W := by
        rw [Matrix.transpose_mul]
        noncomm_ring
      _ = W.transpose * W := by rw [hQP]; simp
      _ = 1 := hWW

/--
[_root_.Matrix.PosDef.exists_isUnit_transpose_mul_mul_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
public abbrev Matrix_PosDef_exists_isUnit_transpose_mul_mul_eq_one_eq
  [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
-- given
  (hP : P.PosDef) :
-- imply
  ∃ Q : Matrix n n ℝ, IsUnit Q ∧ Q.transpose * P * Q = 1 := by
-- proof
  apply Matrix.PosDef.exists_isUnit_transpose_mul_mul_eq_one hP


/--
[simulDiag_invSqrt_sq](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
@[path]
private lemma main
  {x : ℝ}
-- given
  (h : x > 0) :
-- imply
  (√x)⁻¹ * x * (√x)⁻¹ = 1 :=
-- proof
  MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_invSqrt_sq x h

/--
[simulDiag_isSymm_congr](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
@[path]
private lemma simulDiag_isSymm_congr_path
  {S : Matrix n n ℝ} [Fintype n]
-- given
  (Q : Matrix n n ℝ) (h : S.IsSymm) :
-- imply
  (Q.transpose * S * Q).IsSymm :=
-- proof
  MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_isSymm_congr Q h

/--
[exists_isUnit_transpose_mul_mul_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
@[path]
private lemma exists_isUnit_transpose_mul_mul_eq_one_path
  {P : Matrix n n ℝ} [Fintype n] [DecidableEq n]
-- given
  (h : P.PosDef) :
-- imply
  ∃ Q : Matrix n n ℝ, IsUnit Q ∧ Q.transpose * P * Q = 1 :=
-- proof
  Matrix.PosDef.exists_isUnit_transpose_mul_mul_eq_one h

/--
[simulDiag_isSymm_orthogonal_diagonalization](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
@[path]
private lemma simulDiag_isSymm_orthogonal_diagonalization_path
  {M : Matrix n n ℝ} [Fintype n] [DecidableEq n]
-- given
  (h : M.IsSymm) :
-- imply
  ∃ W : Matrix n n ℝ,
    IsUnit W ∧ (W.transpose * M * W).IsDiag ∧ W.transpose * W = 1 :=
-- proof
  MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simulDiag_isSymm_orthogonal_diagonalization h

/--
[simultaneous_diagonalization_posDef](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
@[path]
private lemma simultaneous_diagonalization_posDef_path
  {S P : Matrix n n ℝ} [Fintype n] [DecidableEq n]
-- given
  (h₀ : S.IsSymm) (h₁ : P.PosDef) :
-- imply
  ∃ C : Matrix n n ℝ,
    IsUnit C ∧ (C.transpose * S * C).IsDiag ∧ C.transpose * P * C = 1 :=
-- proof
  MathlibExt.LinearAlgebra.Matrix.SimultaneousDiagonalizationWanted.simultaneous_diagonalization_posDef h₀ h₁

/--
[_root_.Matrix.PosDef.exists_isUnit_transpose_mul_mul_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/SimultaneousDiagonalization.lean)
-/
@[path]
private lemma Matrix_PosDef_exists_isUnit_transpose_mul_mul_eq_one_eq_path
  {P : Matrix n n ℝ} [Fintype n] [DecidableEq n]
-- given
  (h : P.PosDef) :
-- imply
  ∃ Q : Matrix n n ℝ, IsUnit Q ∧ Q.transpose * P * Q = 1 :=
-- proof
  Matrix_PosDef_exists_isUnit_transpose_mul_mul_eq_one_eq h


-- created on 2026-10-20
-- updated on 2026-12-16
