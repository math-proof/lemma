module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


variable [Field K]
/--
[lu_lower_mul_apply_diag](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma main {n : ℕ} {M N : Matrix (Fin n) (Fin n) K}
  (hM : M.IsLowerTriangular) (hN : N.IsLowerTriangular) (i : Fin n) :
  (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  classical
  apply Finset.sum_eq_single i
  · intro j _ hji
    obtain hji | hji := lt_or_gt_of_ne hji
    · rw [hN hji, mul_zero]
    · rw [hM hji, zero_mul]
  · simp



variable [Field K]


/--
[lu_lower_mul_apply_diag](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_lower_mul_apply_diag := @_root_.main
/--
[lu_det_eq_one_of_lower_unit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_det_eq_one_of_lower_unit_path {n : ℕ} (L : Matrix (Fin n) (Fin n) K)
  (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i = 1) : L.det = 1 := by
  rw [Matrix.det_of_isLowerTriangular L hL]
  simp [hdiag]



variable [Field K]


/--
[lu_det_eq_one_of_lower_unit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_det_eq_one_of_lower_unit := @_root_.lu_det_eq_one_of_lower_unit_path
/--
[lu_lower_inv_unit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_lower_inv_unit_path {n : ℕ} (L : Matrix (Fin n) (Fin n) K)
  (hL : L.IsLowerTriangular) (hdiag : ∀ i, L i i = 1) :
  L⁻¹.IsLowerTriangular ∧ ∀ i, L⁻¹ i i = 1 := by
  have hdet : IsUnit L.det := by
    rw [lu_det_eq_one_of_lower_unit_path L hL hdiag]
    exact isUnit_one
  let hInv : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
  have hinv : L⁻¹.IsLowerTriangular :=
    @Matrix.blockTriangular_inv_of_blockTriangular _ _ _ L _ _ _ _ _ hInv hL
  refine ⟨hinv, fun i ↦ ?_⟩
  have hi := congr_fun (congr_fun (Matrix.nonsing_inv_mul L hdet) i) i
  rw [main hinv hL i, hdiag i] at hi
  simpa using hi



variable [Field K]


/--
[lu_lower_inv_unit](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_lower_inv_unit := @_root_.lu_lower_inv_unit_path
/--
[lu_upper_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_upper_inv_path {n : ℕ} (U : Matrix (Fin n) (Fin n) K)
  (hU : U.IsUpperTriangular) (hdet : IsUnit U.det) : U⁻¹.IsUpperTriangular := by
  let hInv : Invertible U := Matrix.invertibleOfIsUnitDet U hdet
  exact @Matrix.blockTriangular_inv_of_blockTriangular _ _ _ U _ _ _ _ _ hInv hU



variable [Field K]


/--
[lu_upper_inv](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_upper_inv := @_root_.lu_upper_inv_path
/--
[lu_lower_upper_unit_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_lower_upper_unit_eq_one_path {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
  (hLower : M.IsLowerTriangular) (hUpper : M.IsUpperTriangular)
  (hdiag : ∀ i, M i i = 1) : M = 1 := by
  ext i j
  obtain hij | rfl | hji := lt_trichotomy i j
  · rw [hLower hij]
    simp [hij.ne]
  · simpa using hdiag i
  · rw [hUpper hji]
    simp [hji.ne']



variable [Field K]


/--
[lu_lower_upper_unit_eq_one](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_lower_upper_unit_eq_one := @_root_.lu_lower_upper_unit_eq_one_path
/--
[lu_unique_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_unique_aux_path (n : ℕ) (A L₁ L₂ U₁ U₂ : Matrix (Fin n) (Fin n) K)
  (hA : IsUnit A.det)
  (hL₁ : L₁.IsLowerTriangular) (hU₁ : U₁.IsUpperTriangular) (hd₁ : ∀ i, L₁ i i = 1)
  (hL₂ : L₂.IsLowerTriangular) (hU₂ : U₂.IsUpperTriangular) (hd₂ : ∀ i, L₂ i i = 1)
  (e₁ : A = L₁ * U₁) (e₂ : A = L₂ * U₂) :
  L₁ = L₂ ∧ U₁ = U₂ := by
  have hdetL₁ : L₁.det = 1 := lu_det_eq_one_of_lower_unit_path L₁ hL₁ hd₁
  have hdetL₂ : L₂.det = 1 := lu_det_eq_one_of_lower_unit_path L₂ hL₂ hd₂
  have hunitL₂ : IsUnit L₂.det := by
    rw [hdetL₂]
    exact isUnit_one
  have hdetU₁ : U₁.det = A.det := by
    rw [e₁, Matrix.det_mul, hdetL₁, one_mul]
  have hunitU₁ : IsUnit U₁.det := by
    rwa [hdetU₁]
  obtain ⟨hL₂inv, hdL₂inv⟩ := lu_lower_inv_unit_path L₂ hL₂ hd₂
  have hU₁inv : U₁⁻¹.IsUpperTriangular := lu_upper_inv_path U₁ hU₁ hunitU₁
  have hfac : L₁ * U₁ = L₂ * U₂ := e₁.symm.trans e₂
  have he := congrArg (fun M ↦ L₂⁻¹ * M * U₁⁻¹) hfac
  have hcommon : L₂⁻¹ * L₁ = U₂ * U₁⁻¹ := by
    calc
      L₂⁻¹ * L₁ = (L₂⁻¹ * L₁) * (U₁ * U₁⁻¹) := by
        rw [Matrix.mul_nonsing_inv U₁ hunitU₁, Matrix.mul_one]
      _ = L₂⁻¹ * (L₁ * U₁) * U₁⁻¹ := by simp only [Matrix.mul_assoc]
      _ = L₂⁻¹ * (L₂ * U₂) * U₁⁻¹ := he
      _ = (L₂⁻¹ * L₂) * (U₂ * U₁⁻¹) := by simp only [Matrix.mul_assoc]
      _ = U₂ * U₁⁻¹ := by rw [Matrix.nonsing_inv_mul L₂ hunitL₂, Matrix.one_mul]
  have hcommonLower : (L₂⁻¹ * L₁).IsLowerTriangular := hL₂inv.mul hL₁
  have hcommonUpper : (L₂⁻¹ * L₁).IsUpperTriangular := by
    rw [hcommon]
    exact hU₂.mul hU₁inv
  have hcommonDiag : ∀ i, (L₂⁻¹ * L₁) i i = 1 := by
    intro i
    rw [main hL₂inv hL₁ i, hdL₂inv i, hd₁ i, one_mul]
  have hcommonOne : L₂⁻¹ * L₁ = 1 :=
    lu_lower_upper_unit_eq_one_path _ hcommonLower hcommonUpper hcommonDiag
  have hL : L₁ = L₂ := by
    calc
      L₁ = 1 * L₁ := (Matrix.one_mul L₁).symm
      _ = (L₂ * L₂⁻¹) * L₁ := by rw [Matrix.mul_nonsing_inv L₂ hunitL₂]
      _ = L₂ * (L₂⁻¹ * L₁) := Matrix.mul_assoc _ _ _
      _ = L₂ * 1 := by rw [hcommonOne]
      _ = L₂ := Matrix.mul_one _
  have hupperOne : U₂ * U₁⁻¹ = 1 := hcommon.symm.trans hcommonOne
  have hU : U₂ = U₁ := by
    calc
      U₂ = U₂ * 1 := (Matrix.mul_one U₂).symm
      _ = U₂ * (U₁⁻¹ * U₁) := by rw [Matrix.nonsing_inv_mul U₁ hunitU₁]
      _ = (U₂ * U₁⁻¹) * U₁ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * U₁ := by rw [hupperOne]
      _ = U₁ := Matrix.one_mul _
  exact ⟨hL, hU.symm⟩



variable [Field K]


/--
[lu_unique_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_unique_aux := @_root_.lu_unique_aux_path
/--
[lu_fromBlocks_lower](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_fromBlocks_lower_path {n : ℕ} (L : Matrix (Fin n) (Fin n) K)
  (C : Matrix (Fin 1) (Fin n) K) (D : Matrix (Fin 1) (Fin 1) K)
  (hL : L.IsLowerTriangular) :
  (Matrix.fromBlocks L 0 C D).BlockTriangular
    (fun i ↦ OrderDual.toDual
      ((finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) i)) := by
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · apply hL
    simp only [finSumFinEquiv_apply_left] at hij
    exact (Fin.castAddOrderEmb 1).lt_iff_lt.mp hij
  · rfl
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hij
    change n + i.val < j.val at hij
    omega
  · fin_cases i
    fin_cases j
    exact (lt_irrefl _ hij).elim



variable [Field K]


/--
[lu_fromBlocks_lower](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_fromBlocks_lower := @_root_.lu_fromBlocks_lower_path
/--
[lu_fromBlocks_upper](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_fromBlocks_upper_path {n : ℕ} (U : Matrix (Fin n) (Fin n) K)
  (B : Matrix (Fin n) (Fin 1) K) (D : Matrix (Fin 1) (Fin 1) K)
  (hU : U.IsUpperTriangular) :
  (Matrix.fromBlocks U B 0 D).BlockTriangular
    (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) := by
  intro i j hij
  rcases i with i | i <;> rcases j with j | j
  · apply hU
    simp only [finSumFinEquiv_apply_left] at hij
    exact (Fin.castAddOrderEmb 1).lt_iff_lt.mp hij
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right] at hij
    change n + j.val < i.val at hij
    omega
  · rfl
  · fin_cases i
    fin_cases j
    exact (lt_irrefl _ hij).elim



variable [Field K]


/--
[lu_fromBlocks_upper](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_fromBlocks_upper := @_root_.lu_fromBlocks_upper_path
/--
[lu_block_factor](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_block_factor_path {n : ℕ}
  (A : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) K)
  (L₀ U₀ : Matrix (Fin n) (Fin n) K)
  (hL₀ : L₀.IsLowerTriangular) (hU₀ : U₀.IsUpperTriangular)
  (hd₀ : ∀ i, L₀ i i = 1) (hfac : A.toBlocks₁₁ = L₀ * U₀)
  (hdet : A.toBlocks₁₁.det ≠ 0) :
  ∃ L U : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) K,
    L.BlockTriangular
      (fun i ↦ OrderDual.toDual
        ((finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) i)) ∧
      U.BlockTriangular (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1)) ∧
      (∀ i, L i i = 1) ∧ A = L * U := by
  have hdetL₀ : L₀.det = 1 := lu_det_eq_one_of_lower_unit_path L₀ hL₀ hd₀
  have hunitL₀ : IsUnit L₀.det := by
    rw [hdetL₀]
    exact isUnit_one
  have hdetU₀ : U₀.det ≠ 0 := by
    intro hzero
    apply hdet
    rw [hfac, Matrix.det_mul, hzero, mul_zero]
  have hunitU₀ : IsUnit U₀.det := isUnit_iff_ne_zero.mpr hdetU₀
  let X := A.toBlocks₂₁ * U₀⁻¹
  let Y := L₀⁻¹ * A.toBlocks₁₂
  let Z := A.toBlocks₂₂ - X * Y
  let L := Matrix.fromBlocks L₀ 0 X (1 : Matrix (Fin 1) (Fin 1) K)
  let U := Matrix.fromBlocks U₀ Y 0 Z
  refine ⟨L, U, lu_fromBlocks_lower_path L₀ X 1 hL₀,
    lu_fromBlocks_upper_path U₀ Y Z hU₀, ?_, ?_⟩
  · intro i
    obtain i | i := i
    · exact hd₀ i
    · fin_cases i
      simp [L]
  · dsimp [L, U]
    rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_toBlocks A]
    congr 1
    · simp [hfac]
    · simpa [Y] using
      (Matrix.mul_nonsing_inv_cancel_left L₀ A.toBlocks₁₂ hunitL₀).symm
    · simpa [X] using
      (Matrix.nonsing_inv_mul_cancel_right U₀ A.toBlocks₂₁ hunitU₀).symm
    · simp [Z]



variable [Field K]
omit [Field K] in


/--
[lu_block_factor](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_block_factor := @_root_.lu_block_factor_path
/--
[lu_reindexed_topLeft](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_reindexed_topLeft_path {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
  (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm A).toBlocks₁₁ =
    A.submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  simp only [Matrix.toBlocks₁₁, Matrix.reindex_apply, Matrix.of_apply,
    Matrix.submatrix_apply]
  change A (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) =
    A i.castSucc j.castSucc
  have hi : Fin.castAdd 1 i = i.castSucc := Fin.ext rfl
  have hj : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl
  rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left, hi, hj]



variable [Field K]


/--
[lu_reindexed_topLeft](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_reindexed_topLeft := @_root_.lu_reindexed_topLeft_path
/--
[lu_leading_topLeft_nonzero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_leading_topLeft_nonzero_path {n : ℕ}
  (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
  (h : ∀ (k : ℕ) (hk : k ≤ n + 1),
    Matrix.det (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) ≠ 0) :
  ∀ (k : ℕ) (hk : k ≤ n),
    Matrix.det ((A.submatrix Fin.castSucc Fin.castSucc).submatrix
      (Fin.castLE hk) (Fin.castLE hk)) ≠ 0 := by
  intro k hk
  simpa only [Matrix.submatrix_submatrix, Function.comp_def, Fin.castSucc_castLE] using
    h k (Nat.le.step hk)



variable [Field K]


/--
[lu_leading_topLeft_nonzero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_leading_topLeft_nonzero := @_root_.lu_leading_topLeft_nonzero_path
/--
[lu_exists_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_exists_aux_path (n : ℕ) (A : Matrix (Fin n) (Fin n) K)
  (h : ∀ (k : ℕ) (hk : k ≤ n),
    Matrix.det (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) ≠ 0) :
  ∃ L U : Matrix (Fin n) (Fin n) K,
    L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i, L i i = 1) ∧ A = L * U := by
  induction n with
  | zero =>
    refine ⟨1, A, Matrix.blockTriangular_one, ?_, ?_, by simp⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  | succ n ih =>
    let A₀ := A.submatrix Fin.castSucc Fin.castSucc
    have h₀ : ∀ (k : ℕ) (hk : k ≤ n),
      Matrix.det (A₀.submatrix (Fin.castLE hk) (Fin.castLE hk)) ≠ 0 := by
      dsimp [A₀]
      exact lu_leading_topLeft_nonzero_path A h
    obtain ⟨L₀, U₀, hL₀, hU₀, hd₀, hfac₀⟩ := ih A₀ h₀
    let A' := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm A
    have htop : A'.toBlocks₁₁ = A₀ := by
      dsimp [A']
      exact lu_reindexed_topLeft_path A
    have hfac : A'.toBlocks₁₁ = L₀ * U₀ := htop.trans hfac₀
    have hdetA₀ : A₀.det ≠ 0 := by
      have hc : Fin.castLE (Nat.le_succ n) = Fin.castSucc := by
        funext i
        exact Fin.ext rfl
      dsimp [A₀]
      simpa only [hc] using h n (Nat.le_succ n)
    have hdet : A'.toBlocks₁₁.det ≠ 0 := by
      rwa [htop]
    obtain ⟨L', U', hL', hU', hd', hfac'⟩ :=
      lu_block_factor_path A' L₀ U₀ hL₀ hU₀ hd₀ hfac hdet
    let L := Matrix.reindex finSumFinEquiv finSumFinEquiv L'
    let U := Matrix.reindex finSumFinEquiv finSumFinEquiv U'
    have hL : L.IsLowerTriangular := by
      have hcomp : L'.BlockTriangular
        (OrderDual.toDual ∘ (finSumFinEquiv : Fin n ⊕ Fin 1 ≃ Fin (n + 1))) := by
        intro i j hij
        exact hL' hij
      exact (Matrix.blockTriangular_reindex_iff (M := L')
        (b := OrderDual.toDual) (e := finSumFinEquiv)).2 hcomp
    have hU : U.IsUpperTriangular := by
      refine (Matrix.blockTriangular_reindex_iff (M := U')
        (b := id) (e := finSumFinEquiv)).2 ?_
      intro i j hij
      exact hU' hij
    have hd : ∀ i, L i i = 1 := by
      intro i
      dsimp [L]
      exact hd' _
    refine ⟨L, U, hL, hU, hd, ?_⟩
    have hback : Matrix.reindex finSumFinEquiv finSumFinEquiv A' = A := by
      dsimp [A']
      ext i j
      simp
    have hmul : Matrix.reindex finSumFinEquiv finSumFinEquiv (L' * U') =
      Matrix.reindex finSumFinEquiv finSumFinEquiv L' *
        Matrix.reindex finSumFinEquiv finSumFinEquiv U' := by
      simpa only [Matrix.reindex_apply] using
        (Matrix.submatrix_mul_equiv L' U' finSumFinEquiv.symm finSumFinEquiv.symm
          finSumFinEquiv.symm).symm
    dsimp [L, U]
    exact hback.symm.trans ((congrArg
      (fun M ↦ Matrix.reindex finSumFinEquiv finSumFinEquiv M) hfac').trans hmul)


/--
[lu_exists_aux](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.lu_exists_aux := @_root_.lu_exists_aux_path



/--
[exists_lu_decomposition_of_minors_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma exists_lu_decomposition_of_minors_ne_zero_path
  [Field K]
  {n : ℕ}
  {A : Matrix (Fin n) (Fin n) K}
-- given
  (h : ∀ (k : ℕ) (hk : k ≤ n), Matrix.det (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) ≠ 0) :
-- imply
  ∃ L U : Matrix (Fin n) (Fin n) K,
    L.IsLowerTriangular ∧ U.IsUpperTriangular ∧ (∀ i, L i i = 1) ∧ A = L * U :=
-- proof
lu_exists_aux_path n A h


/--
[exists_lu_decomposition_of_minors_ne_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.LUDecompositionWanted.exists_lu_decomposition_of_minors_ne_zero := @_root_.exists_lu_decomposition_of_minors_ne_zero_path



/--
[lu_decomposition_unique](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/LUDecomposition.lean)
-/
@[path]
private lemma lu_decomposition_unique_path
  [Field K]
  {n : ℕ}
  {A L₁ L₂ U₁ U₂ : Matrix (Fin n) (Fin n) K}
-- given
  (hA : IsUnit A.det)
  (hL₁ : L₁.IsLowerTriangular)
  (hU₁ : U₁.IsUpperTriangular)
  (hd₁ : ∀ i, L₁ i i = 1)
  (hL₂ : L₂.IsLowerTriangular)
  (hU₂ : U₂.IsUpperTriangular)
  (hd₂ : ∀ i, L₂ i i = 1)
  (e₁ : A = L₁ * U₁)
  (e₂ : A = L₂ * U₂) :
-- imply
  L₁ = L₂ ∧ U₁ = U₂ := by
-- proof
  exact lu_unique_aux_path n A L₁ L₂ U₁ U₂ hA hL₁ hU₁ hd₁ hL₂ hU₂ hd₂ e₁ e₂


-- created on 2026-10-20
-- updated on 2026-12-30