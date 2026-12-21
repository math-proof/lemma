module
public import Initialize.Tactic.Attr.Basic
public import Syntax.LinearAlgebra.Matrix.Pow
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Def.LinearAlgebra.Matrix.GaussPivot.Part2
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
open MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted


/--
[gaussPivot_elimStep](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma main
  [Field K] [Fintype m] [DecidableEq m] [LinearOrder m]
  {A : Matrix m n K}
  {i₀ : m}
  {j : n}
-- given
  (r : m)
  (h : A i₀ j ≠ 0) :
-- imply
  ∃ P : Matrix m m K, P.IsLowerTriangular ∧ (∀ i, P.diag i = 1) ∧
    ∀ i > r, (P * A.submatrix (Equiv.swap r i₀) id) i j = 0 := by
-- proof
  let A' := A.submatrix (Equiv.swap r i₀) id
  let P : Matrix m m K := fun i k =>
    (if i = k then 1 else 0) - if k = r ∧ r < i then A' i j / A' r j else 0
  have h_pivot : A' r j ≠ 0 := by
    simpa [A'] using h
  refine ⟨P, ?_, ?_, ?_⟩
  ·
    intro i k hik
    have hne : i ≠ k := ne_of_lt hik
    have hnot : ¬(k = r ∧ r < i) := by
      rintro ⟨rfl, hri⟩
      exact lt_asymm hik hri
    simp [P, hne, hnot]
  ·
    intro i
    have hnot : ¬(i = r ∧ r < i) := by
      rintro ⟨rfl, hri⟩
      exact lt_irrefl _ hri
    change P i i = 1
    simp [P, hnot]
  ·
    intro i hri
    change (P * A') i j = 0
    rw [Matrix.mul_apply]
    change (∑ k, ((if i = k then 1 else 0) - if k = r ∧ r < i then A' i j / A' r j else 0) * A' k j) = 0
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    simp [hri, h_pivot]
/--
[gaussPivot_isRowEchelon_of_zeroFirstColumn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivot_isRowEchelon_of_zeroFirstColumn_path
  [Zero K]
  {p q : ℕ}
  {A : K ^ [p, (q + 1)]}
-- given
  (h_zero : ∀ i, A i 0 = 0) (h_tail : (A.submatrix id Fin.succ).IsRowEchelon) :
-- imply
  A.IsRowEchelon := by
-- proof
  intro i₁ i₂ hi j₂ hleft
  cases j₂ using Fin.cases with
  | zero => exact h_zero i₂
  | succ j =>
    apply h_tail hi
    intro k hk
    exact hleft k.succ (Fin.succ_lt_succ_iff.mpr hk)
/--
[gaussPivot_isRowEchelon_of_pivot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivot_isRowEchelon_of_pivot_path
  [Zero K]
  {p q : ℕ}
  {A : K ^ [(p + 1), (q + 1)]}
-- given
  (h_pivot : A 0 0 ≠ 0) (h_zero : ∀ i : Fin p, A i.succ 0 = 0)
  (h_tail : (A.submatrix Fin.succ Fin.succ).IsRowEchelon) :
-- imply
  A.IsRowEchelon := by
-- proof
  intro i₁ i₂ hi j₂ hleft
  cases i₁ using Fin.cases with
  | zero =>
    cases j₂ using Fin.cases with
    | zero =>
      have hi₂ : 0 < i₂ := hi
      obtain ⟨i₂, rfl⟩ := Fin.eq_succ_of_ne_zero (by omega : i₂ ≠ 0)
      exact h_zero i₂
    | succ j =>
      exact (h_pivot (hleft 0 (Fin.succ_pos j))).elim
  | succ i₁ =>
    cases i₂ using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hi).elim
    | succ i₂ =>
      cases j₂ using Fin.cases with
      | zero => exact h_zero i₂
      | succ j =>
        apply h_tail (Fin.succ_lt_succ_iff.mp hi)
        intro k hk
        exact hleft k.succ (Fin.succ_lt_succ_iff.mpr hk)
/--
[gaussPivot_hasDecomposition_of_zeroFirstColumn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivot_hasDecomposition_of_zeroFirstColumn_path
  [Field K]
  {p q : ℕ}
  {A : K ^ [p, (q + 1)]}
-- given
  (h_zero : ∀ i, A i 0 = 0)
  (h_tail : gaussPivotHasDecomposition (A.submatrix id Fin.succ)) :
-- imply
  gaussPivotHasDecomposition A := by
-- proof
  obtain ⟨L, σ, hL, h_diag, hechelon⟩ := h_tail
  refine ⟨L, σ, hL, h_diag, gaussPivot_isRowEchelon_of_zeroFirstColumn_path ?_ ?_⟩
  ·
    intro i
    rw [Matrix.mul_apply]
    simp [h_zero]
  ·
    have heq :
      (L * A.submatrix σ id).submatrix id Fin.succ =
        L * (A.submatrix id Fin.succ).submatrix σ id := by
      ext i j
      simp [Matrix.mul_apply]
    rwa [heq]
/--
[gaussPivotBorderLower_isLowerTriangular](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivotBorderLower_isLowerTriangular_path
  [Zero K] [One K]
  {p : ℕ}
  {d : Fin p → K}
  {L₀ : K ^ [p, p]}
-- given
  (h_L₀ : L₀.IsLowerTriangular) :
-- imply
  (gaussPivotBorderLower d L₀).IsLowerTriangular := by
-- proof
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (lt_irrefl _ hij).elim
    | succ j => simp [gaussPivotBorderLower]
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ j => exact h_L₀ (Fin.succ_lt_succ_iff.mp hij)
/--
[gaussPivotBorderLower_diag](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivotBorderLower_diag_path
  [Zero K] [One K]
  {p : ℕ}
  {d : Fin p → K}
  {L₀ : K ^ [p, p]}
-- given
  (h_diag : ∀ i, L₀.diag i = 1) :
-- imply
  ∀ i, (gaussPivotBorderLower d L₀).diag i = 1 := by
-- proof
  intro i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => exact h_diag i
/--
[gaussPivotBorderLower_mul_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivotBorderLower_mul_zero_path
  [Semiring K]
  {p : ℕ}
-- given
  (d : Fin p → K)
  (L₀ : K ^ [p, p])
  (B : Matrix (Fin (p + 1)) n K) (j : n) :
-- imply
  (gaussPivotBorderLower d L₀ * B) 0 j = B 0 j := by
-- proof
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [gaussPivotBorderLower]
/--
[gaussPivotBorderLower_mul_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivotBorderLower_mul_succ_path
  [Semiring K]
  {p : ℕ}
-- given
  (d : Fin p → K)
  (L₀ : K ^ [p, p])
  (B : Matrix (Fin (p + 1)) n K) (i : Fin p) (j : n) :
-- imply
  (gaussPivotBorderLower d L₀ * B) i.succ j =
    d[i] * B 0 j + ∑ k, L₀ i k * B k.succ j := by
-- proof
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  simp [gaussPivotBorderLower]
  rfl
/--
[gaussPivot_hasDecomposition_of_pivot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivot_hasDecomposition_of_pivot_path
  [Field K]
  {p q : ℕ}
  {A : K ^ [(p + 1), (q + 1)]}
  {i₀ : Fin (p + 1)}
-- given
  (h_i₀ : A i₀ 0 ≠ 0)
  (h_ind : ∀ D : K ^ [p, q], gaussPivotHasDecomposition D) :
-- imply
  gaussPivotHasDecomposition A := by
-- proof
  let A' := A.submatrix (Equiv.swap 0 i₀) id
  have h_pivot : A' 0 0 ≠ 0 := by
    simpa [A'] using h_i₀
  let c (i : Fin p) : K := A' i.succ 0 / A' 0 0
  let D : K ^ [p, q] := fun i j =>
    A' i.succ j.succ - c i * A' 0 j.succ
  obtain ⟨L₀, τ, h_L₀, hdiag₀, hechelon₀⟩ := h_ind D
  let d (i : Fin p) : K := -∑ k, L₀ i k * c (τ k)
  let L := gaussPivotBorderLower d L₀
  let σ := (gaussPivotLiftPerm τ).trans (Equiv.swap 0 i₀)
  refine ⟨L, σ, gaussPivotBorderLower_isLowerTriangular_path h_L₀,
    gaussPivotBorderLower_diag_path hdiag₀, ?_⟩
  apply gaussPivot_isRowEchelon_of_pivot_path
  ·
    change (gaussPivotBorderLower d L₀ * A.submatrix σ id) 0 0 ≠ 0
    rw [gaussPivotBorderLower_mul_zero_path]
    simpa [σ, A'] using h_pivot
  ·
    intro i
    change (gaussPivotBorderLower d L₀ * A.submatrix σ id) i.succ 0 = 0
    rw [gaussPivotBorderLower_mul_succ_path]
    change d i * A' 0 0 + ∑ k, L₀ i k * A' (τ k).succ 0 = 0
    have hsum :
      (∑ k, L₀ i k * c (τ k)) * A' 0 0 =
        ∑ k, L₀ i k * A' (τ k).succ 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      simp [c, mul_assoc, h_pivot]
    simp only [d, neg_mul]
    rw [hsum, neg_add_cancel]
  ·
    have heq :
      (L * A.submatrix σ id).submatrix Fin.succ Fin.succ =
        L₀ * D.submatrix τ id := by
      ext i j
      change (gaussPivotBorderLower d L₀ * A.submatrix σ id) i.succ j.succ =
        (L₀ * D.submatrix τ id) i j
      rw [gaussPivotBorderLower_mul_succ_path, Matrix.mul_apply]
      change d i * A' 0 j.succ + ∑ k, L₀ i k * A' (τ k).succ j.succ =
        ∑ k, L₀ i k * (A' (τ k).succ j.succ - c (τ k) * A' 0 j.succ)
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc]
      rw [← Finset.sum_mul]
      simp [d]
      ring
    rwa [heq]
/--
[gaussPivot_finHasDecomposition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivot_finHasDecomposition_path
  [Field K]
  {p q : ℕ}
-- given
  (A : K ^ [p, q]) :
-- imply
  gaussPivotHasDecomposition A := by
-- proof
  induction q generalizing p with
  | zero =>
    refine ⟨1, Equiv.refl _, Matrix.blockTriangular_one, ?_, ?_⟩
    ·
      intro i
      simp
    ·
      intro i₁ i₂ hi j₂
      exact Fin.elim0 j₂
  | succ q h_ind =>
    cases p with
    | zero =>
      refine ⟨1, Equiv.refl _, Matrix.blockTriangular_one, ?_, ?_⟩
      ·
        intro i
        exact Fin.elim0 i
      ·
        intro i₁
        exact Fin.elim0 i₁
    | succ p =>
      if h_zero : ∀ i, A i 0 = 0 then
        exact gaussPivot_hasDecomposition_of_zeroFirstColumn_path (A := A) h_zero (h_ind _)
      else
        obtain ⟨i₀, h_i₀⟩ := not_forall.mp h_zero
        exact gaussPivot_hasDecomposition_of_pivot_path (A := A) (i₀ := i₀) h_i₀ fun D => h_ind D
/--
[gaussPivot_isRowEchelon_of_submatrix_orderIso](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gaussPivot_isRowEchelon_of_submatrix_orderIso_path
  [Zero K] [LinearOrder r] [LinearOrder c]
  [LinearOrder m] [LinearOrder n]
  {A : Matrix m n K}
  {e_r : OrderIso r m}
  {e_c : OrderIso c n}
-- given
  (h_A : (A.submatrix e_r e_c).IsRowEchelon) :
-- imply
  A.IsRowEchelon := by
-- proof
  intro i₁ i₂ hi j₂ hleft
  have hi' : e_r.symm i₁ < e_r.symm i₂ := by
    simpa using hi
  have h_zero := h_A hi' (j₂ := e_c.symm j₂) fun j₁ hj₁ => by
    have hj₁' : e_c j₁ < j₂ := by
      simpa only [e_c.apply_symm_apply] using (e_c.lt_iff_lt.mpr hj₁)
    simpa only [Matrix.submatrix_apply, e_r.apply_symm_apply] using hleft (e_c j₁) hj₁'
  simpa using h_zero
/--
[exists_unitLowerTriangular_mul_submatrix_isRowEchelon](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
and then multiplying by one unit lower-triangular matrix.
-/
@[path]
private lemma exists_unitLowerTriangular_path
  [Field K] [Fintype m] [LinearOrder m]
  [Finite n] [LinearOrder n]
-- given
  (A : Matrix m n K) :
-- imply
  ∃ (L : Matrix m m K) (σ : Equiv.Perm m),
    L.IsLowerTriangular ∧ (∀ i, L.diag i = 1) ∧
      (L * A.submatrix σ id).IsRowEchelon := by
-- proof
  let _ : Fintype n := Fintype.ofFinite n
  let em : OrderIso (Fin (Fintype.card m)) m := Fintype.orderIsoFinOfCardEq m rfl
  let en : OrderIso (Fin (Fintype.card n)) n := Fintype.orderIsoFinOfCardEq n rfl
  let A₀ := A.submatrix em en
  obtain ⟨L₀, σ₀, h_L₀, hdiag₀, hechelon₀⟩ := gaussPivot_finHasDecomposition_path A₀
  let L := L₀.submatrix em.symm em.symm
  let σ : Equiv.Perm m := em.symm.toEquiv.trans (σ₀.trans em.toEquiv)
  refine ⟨L, σ, ?_, ?_, ?_⟩
  ·
    intro i j hij
    change L₀ (em.symm i) (em.symm j) = 0
    apply h_L₀
    simpa using hij
  ·
    intro i
    change L₀.diag (em.symm i) = 1
    exact hdiag₀ _
  ·
    apply gaussPivot_isRowEchelon_of_submatrix_orderIso_path (e_r := em) (e_c := en)
    have heq :
      (L * A.submatrix σ id).submatrix em en =
        L₀ * A₀.submatrix σ₀ id := by
      rw [Matrix.submatrix_mul L (A.submatrix σ id) em em en em.bijective]
      ext i j
      simp [L, A₀, σ, Matrix.submatrix_submatrix, Matrix.mul_apply, Function.comp_apply]
    rwa [heq]
/--
[gauss_pivot_elim_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma gauss_pivot_elim_step_path
  [Field K] [Fintype m] [DecidableEq m] [LinearOrder m] [Fintype n] [DecidableEq n] [LinearOrder n]
  {A : Matrix m n K}
  {r i₀ : m}
  {j : n}
-- given
  (h : A i₀ j ≠ 0) :
-- imply
  ∃ P : Matrix m m K, P.IsLowerTriangular ∧ (∀ i, P.diag i = 1) ∧
    ∀ i > r, (P * A.submatrix (Equiv.swap r i₀) id) i j = 0 :=
-- proof
  main (A := A) (i₀ := i₀) (j := j) r h
/--
[exists_gauss_elimination_opList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma exists_gauss_elimination_opList_path
  [Field K] [Fintype m] [DecidableEq m] [LinearOrder m] [Fintype n] [DecidableEq n] [LinearOrder n]
  {A : Matrix m n K} :
-- imply
  ∃ (ops : List (Matrix m m K)) (σ : Equiv.Perm m),
    (∀ M ∈ ops, M.IsLowerTriangular ∧ ∀ i, M.diag i = 1) ∧
    (ops.prod * A.submatrix σ id).IsRowEchelon := by
-- proof
  obtain ⟨L, σ, hL, h_diag, hechelon⟩ :=
    exists_unitLowerTriangular_path A
  refine ⟨[L], σ, ?_, ?_⟩
  ·
    intro M hM
    simp only [List.mem_singleton] at hM
    subst M
    exact ⟨hL, h_diag⟩
  · simpa using hechelon
/--
[_root_.Matrix.exists_unitLowerTriangular_mul_submatrix_isRowEchelon](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
@[path]
private lemma matrix_exists_unitLowerTriangular_eq_path
  [Field K] [Fintype m] [LinearOrder m] [Finite n] [LinearOrder n]
  {A : Matrix m n K} :
-- imply
  ∃ (L : Matrix m m K) (σ : Equiv.Perm m),
    L.IsLowerTriangular ∧ (∀ i, L.diag i = 1) ∧
    (L * A.submatrix σ id).IsRowEchelon := by
-- proof
  apply exists_unitLowerTriangular_path A
/--
[gaussPivot_elimStep](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivot_elimStep
  {K m n : Type*} [Field K] [Fintype m] [DecidableEq m] [LinearOrder m]
  (A : Matrix m n K) (r i₀ : m) (j : n) (h : A i₀ j ≠ 0) :
  ∃ P : Matrix m m K, P.IsLowerTriangular ∧ (∀ i, P.diag i = 1) ∧
    ∀ i > r, (P * A.submatrix (Equiv.swap r i₀) id) i j = 0 :=
  main (A := A) (i₀ := i₀) (j := j) r h

/--
[gaussPivot_isRowEchelon_of_zeroFirstColumn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivot_isRowEchelon_of_zeroFirstColumn
  {K : Type*} [Zero K] {p q : ℕ} {A : Matrix (Fin p) (Fin (q + 1)) K}
  (hzero : ∀ i, A i 0 = 0) (htail : (A.submatrix id Fin.succ).IsRowEchelon) :
  A.IsRowEchelon :=
  gaussPivot_isRowEchelon_of_zeroFirstColumn_path hzero htail

/--
[gaussPivot_isRowEchelon_of_pivot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivot_isRowEchelon_of_pivot
  {K : Type*} [Zero K] {p q : ℕ} {A : Matrix (Fin (p + 1)) (Fin (q + 1)) K}
  (hpivot : A 0 0 ≠ 0) (hzero : ∀ i : Fin p, A i.succ 0 = 0)
  (htail : (A.submatrix Fin.succ Fin.succ).IsRowEchelon) : A.IsRowEchelon :=
  gaussPivot_isRowEchelon_of_pivot_path hpivot hzero htail

/--
[gaussPivot_hasDecomposition_of_zeroFirstColumn](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivot_hasDecomposition_of_zeroFirstColumn
  {K : Type*} [Field K] {p q : ℕ} (A : Matrix (Fin p) (Fin (q + 1)) K)
  (hzero : ∀ i, A i 0 = 0)
  (htail : gaussPivotHasDecomposition (A.submatrix id Fin.succ)) :
  gaussPivotHasDecomposition A :=
  gaussPivot_hasDecomposition_of_zeroFirstColumn_path (A := A) hzero htail

/--
[gaussPivotBorderLower_isLowerTriangular](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivotBorderLower_isLowerTriangular
  {K : Type*} [Zero K] [One K] {p : ℕ} {d : Fin p → K}
  {L₀ : Matrix (Fin p) (Fin p) K} (hL₀ : L₀.IsLowerTriangular) :
  (gaussPivotBorderLower d L₀).IsLowerTriangular :=
  gaussPivotBorderLower_isLowerTriangular_path hL₀

/--
[gaussPivotBorderLower_diag](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivotBorderLower_diag
  {K : Type*} [Zero K] [One K] {p : ℕ} {d : Fin p → K}
  {L₀ : Matrix (Fin p) (Fin p) K} (hdiag : ∀ i, L₀.diag i = 1) :
  ∀ i, (gaussPivotBorderLower d L₀).diag i = 1 :=
  gaussPivotBorderLower_diag_path hdiag

/--
[gaussPivotBorderLower_mul_zero](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivotBorderLower_mul_zero
  {K : Type*} [Semiring K] {p : ℕ} (d : Fin p → K)
  (L₀ : Matrix (Fin p) (Fin p) K) {n : Type*}
  (B : Matrix (Fin (p + 1)) n K) (j : n) :
  (gaussPivotBorderLower d L₀ * B) 0 j = B 0 j :=
  gaussPivotBorderLower_mul_zero_path d L₀ B j

/--
[gaussPivotBorderLower_mul_succ](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivotBorderLower_mul_succ
  {K : Type*} [Semiring K] {p : ℕ} (d : Fin p → K)
  (L₀ : Matrix (Fin p) (Fin p) K) {n : Type*}
  (B : Matrix (Fin (p + 1)) n K) (i : Fin p) (j : n) :
  (gaussPivotBorderLower d L₀ * B) i.succ j =
    d i * B 0 j + ∑ k, L₀ i k * B k.succ j :=
  gaussPivotBorderLower_mul_succ_path d L₀ B i j

/--
[gaussPivot_hasDecomposition_of_pivot](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivot_hasDecomposition_of_pivot
  {K : Type*} [Field K] {p q : ℕ}
  (A : Matrix (Fin (p + 1)) (Fin (q + 1)) K) (i₀ : Fin (p + 1))
  (hi₀ : A i₀ 0 ≠ 0)
  (ih : ∀ D : Matrix (Fin p) (Fin q) K, gaussPivotHasDecomposition D) :
  gaussPivotHasDecomposition A :=
  gaussPivot_hasDecomposition_of_pivot_path (A := A) (i₀ := i₀) hi₀ ih

/--
[gaussPivot_finHasDecomposition](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivot_finHasDecomposition
  {K : Type*} [Field K] {p q : ℕ} (A : Matrix (Fin p) (Fin q) K) :
  gaussPivotHasDecomposition A :=
  gaussPivot_finHasDecomposition_path A

/--
[gaussPivot_isRowEchelon_of_submatrix_orderIso](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gaussPivot_isRowEchelon_of_submatrix_orderIso
  {K r c m n : Type*} [Zero K] [LinearOrder r] [LinearOrder c]
  [LinearOrder m] [LinearOrder n] (er : OrderIso r m) (ec : OrderIso c n)
  {A : Matrix m n K} (hA : (A.submatrix er ec).IsRowEchelon) : A.IsRowEchelon :=
  gaussPivot_isRowEchelon_of_submatrix_orderIso_path (e_r := er) (e_c := ec) hA

/--
[exists_unitLowerTriangular_mul_submatrix_isRowEchelon](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
and then multiplying by one unit lower-triangular matrix.
-/
public abbrev _root_.Matrix.exists_unitLowerTriangular_mul_submatrix_isRowEchelon
  {K m n : Type*} [Field K] [Fintype m] [LinearOrder m]
  [Finite n] [LinearOrder n] (A : Matrix m n K) :
  ∃ (L : Matrix m m K) (σ : Equiv.Perm m),
    L.IsLowerTriangular ∧ (∀ i, L.diag i = 1) ∧
      (L * A.submatrix σ id).IsRowEchelon :=
  exists_unitLowerTriangular_path A

/--
[gauss_pivot_elim_step](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.gauss_pivot_elim_step
  [Field K] [Fintype m] [DecidableEq m] [LinearOrder m] [Fintype n] [DecidableEq n] [LinearOrder n]
  {A : Matrix m n K}
  {r i₀ : m}
  {j : n}
  (h : A i₀ j ≠ 0) :
  ∃ P : Matrix m m K, P.IsLowerTriangular ∧ (∀ i, P.diag i = 1) ∧
    ∀ i > r, (P * A.submatrix (Equiv.swap r i₀) id) i j = 0 :=
  gauss_pivot_elim_step_path h

/--
[exists_gauss_elimination_opList](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev MathlibExt.LinearAlgebra.Matrix.GaussPivotWanted.exists_gauss_elimination_opList
  [Field K] [Fintype m] [DecidableEq m] [LinearOrder m] [Fintype n] [DecidableEq n] [LinearOrder n]
  {A : Matrix m n K} :
  ∃ (ops : List (Matrix m m K)) (σ : Equiv.Perm m),
    (∀ M ∈ ops, M.IsLowerTriangular ∧ ∀ i, M.diag i = 1) ∧
    (ops.prod * A.submatrix σ id).IsRowEchelon :=
  exists_gauss_elimination_opList_path (A := A)

/--
[_root_.Matrix.exists_unitLowerTriangular_mul_submatrix_isRowEchelon](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/LinearAlgebra/Matrix/GaussPivot.lean)
-/
public abbrev Matrix_exists_unitLowerTriangular_mul_submatrix_isRowEchelon_eq
  [Field K] [Fintype m] [LinearOrder m] [Finite n] [LinearOrder n]
  {A : Matrix m n K} :
  ∃ (L : Matrix m m K) (σ : Equiv.Perm m),
    L.IsLowerTriangular ∧ (∀ i, L.diag i = 1) ∧
    (L * A.submatrix σ id).IsRowEchelon :=
  matrix_exists_unitLowerTriangular_eq_path (A := A)


-- created on 2026-10-20
-- updated on 2026-12-21
