import Lemma.Tensor.Det.eq.DetToMatrix
import Lemma.Tensor.EqGet0_0
import Lemma.Tensor.GetHstack.eq.Get.of.Lt
import Lemma.Tensor.GetHstack.eq.Get_Sub.of.GtAdd.Ge
import Lemma.Tensor.Mul
open Tensor


private lemma get_blockUpper_castAdd_castAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [m, n])
  (i j : Fin m) :
-- imply
  id (α := Tensor α [])
    (Tensor.vstack (A.hstack C) ((0 : Tensor α [n, m]).hstack B))[i.castAdd n][j.castAdd n] =
    id (α := Tensor α []) A[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get.of.Lt (s := [m + n]) i.isLt (A.hstack C)
      ((0 : Tensor α [n, m]).hstack B)
  have hcell := GetHstack.eq.Get.of.Lt j.isLt A C i
  have hj : (j : ℕ) < m + n := by omega
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : Tensor α [m + n] =>
        id (α := Tensor α []) (t[(j : ℕ)]'hj))
      hrow
  simp only [id] at hget
  simpa [GetElem.getElem] using hget.trans hcell

private lemma ndarray_get_blockUpper_castAdd_castAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [m, n])
  (i j : Fin m) :
-- imply
  id (α := NDArray α [])
    (NDArray.vstack (A.hstack C) ((0 : NDArray α [n, m]).hstack B))[i.castAdd n][j.castAdd n] =
    id (α := NDArray α []) A[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get.of.Lt.ndarray (s := [m + n]) i.isLt (A.hstack C)
      ((0 : NDArray α [n, m]).hstack B)
  have hcell := GetHstack.eq.Get.of.Lt.ndarray j.isLt A C i
  have hj : (j : ℕ) < m + n := by omega
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : NDArray α [m + n] =>
        id (α := NDArray α []) (t[(j : ℕ)]'hj))
      hrow
  simp only [id] at hget
  simpa [GetElem.getElem] using hget.trans hcell

private lemma get_blockUpper_castAdd_natAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [m, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  id (α := Tensor α [])
    (Tensor.vstack (A.hstack C) ((0 : Tensor α [n, m]).hstack B))[i.castAdd n][j.natAdd m] =
    id (α := Tensor α []) C[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get.of.Lt (s := [m + n]) i.isLt (A.hstack C)
      ((0 : Tensor α [n, m]).hstack B)
  have hcell :=
    GetHstack.eq.Get_Sub.of.GtAdd.Ge (m.le_add_right j.val)
      (j.natAdd m).isLt A C i
  have hj := (j.natAdd m).isLt
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : Tensor α [m + n] =>
        id (α := Tensor α []) (t[(j.natAdd m : ℕ)]'hj))
      hrow
  simp only [id] at hget
  simpa [GetElem.getElem, Fin.val_natAdd, Nat.add_sub_cancel_left] using hget.trans hcell

private lemma ndarray_get_blockUpper_castAdd_natAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [m, n])
  (i : Fin m)
  (j : Fin n) :
-- imply
  id (α := NDArray α [])
    (NDArray.vstack (A.hstack C) ((0 : NDArray α [n, m]).hstack B))[i.castAdd n][j.natAdd m] =
    id (α := NDArray α []) C[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get.of.Lt.ndarray (s := [m + n]) i.isLt (A.hstack C)
      ((0 : NDArray α [n, m]).hstack B)
  have hcell :=
    GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray (m.le_add_right j.val)
      (j.natAdd m).isLt A C i
  have hj := (j.natAdd m).isLt
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : NDArray α [m + n] =>
        id (α := NDArray α []) (t[(j.natAdd m : ℕ)]'hj))
      hrow
  simp only [id] at hget
  simpa [GetElem.getElem, Fin.val_natAdd, Nat.add_sub_cancel_left] using hget.trans hcell

private lemma get_blockUpper_natAdd_castAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [m, n])
  (i : Fin n)
  (j : Fin m) :
-- imply
  id (α := Tensor α [])
    (Tensor.vstack (A.hstack C) ((0 : Tensor α [n, m]).hstack B))[i.natAdd m][j.castAdd n] =
    0 := by
-- proof
  have hrow :=
    GetAppend.eq.Get_Sub.of.GtAdd.Ge (s := [m + n]) (m.le_add_right i.val)
      (i.natAdd m).isLt (A.hstack C) ((0 : Tensor α [n, m]).hstack B)
  have hcell := GetHstack.eq.Get.of.Lt j.isLt (0 : Tensor α [n, m]) B i
  have hz := EqGet0_0.fin (α := α) (s := [n, m]) ⟨(i : ℕ), i.isLt⟩
  have hz' := EqGet0_0.fin (α := α) (s := [m]) ⟨(j : ℕ), j.isLt⟩
  have hj : (j : ℕ) < m + n := by omega
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : Tensor α [m + n] =>
        id (α := Tensor α []) (t[(j : ℕ)]'hj))
      hrow
  simp only [id, Nat.add_sub_cancel_left] at hget
  apply Eq.trans hget
  apply Eq.trans hcell
  simp [GetElem.getElem] at hz hz' ⊢
  rwa [hz]

private lemma ndarray_get_blockUpper_natAdd_castAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [m, n])
  (i : Fin n)
  (j : Fin m) :
-- imply
  id (α := NDArray α [])
    (NDArray.vstack (A.hstack C) ((0 : NDArray α [n, m]).hstack B))[i.natAdd m][j.castAdd n] =
    0 := by
-- proof
  have hrow :=
    GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (s := [m + n]) (m.le_add_right i.val)
      (i.natAdd m).isLt (A.hstack C) ((0 : NDArray α [n, m]).hstack B)
  have hcell := GetHstack.eq.Get.of.Lt.ndarray j.isLt (0 : NDArray α [n, m]) B i
  have hz := EqGet0_0.ndarray (α := α) (s := [n, m]) ⟨(i : ℕ), i.isLt⟩
  have hz' := EqGet0_0.ndarray (α := α) (s := [m]) ⟨(j : ℕ), j.isLt⟩
  have hj : (j : ℕ) < m + n := by omega
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : NDArray α [m + n] =>
        id (α := NDArray α []) (t[(j : ℕ)]'hj))
      hrow
  simp only [id, Nat.add_sub_cancel_left] at hget
  apply Eq.trans hget
  apply Eq.trans hcell
  simp [GetElem.getElem] at hz hz' ⊢
  rwa [hz]

private lemma get_blockUpper_natAdd_natAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [m, n])
  (i j : Fin n) :
-- imply
  id (α := Tensor α [])
    (Tensor.vstack (A.hstack C) ((0 : Tensor α [n, m]).hstack B))[i.natAdd m][j.natAdd m] =
    id (α := Tensor α []) B[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get_Sub.of.GtAdd.Ge (s := [m + n]) (m.le_add_right i.val)
      (i.natAdd m).isLt (A.hstack C) ((0 : Tensor α [n, m]).hstack B)
  have hcell :=
    GetHstack.eq.Get_Sub.of.GtAdd.Ge (m.le_add_right j.val)
      (j.natAdd m).isLt (0 : Tensor α [n, m]) B i
  have hj := (j.natAdd m).isLt
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : Tensor α [m + n] =>
        id (α := Tensor α []) (t[(j.natAdd m : ℕ)]'hj))
      hrow
  simp only [id, Nat.add_sub_cancel_left] at hget
  simpa [GetElem.getElem, Fin.val_natAdd] using hget.trans hcell

private lemma ndarray_get_blockUpper_natAdd_natAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [m, n])
  (i j : Fin n) :
-- imply
  id (α := NDArray α [])
    (NDArray.vstack (A.hstack C) ((0 : NDArray α [n, m]).hstack B))[i.natAdd m][j.natAdd m] =
    id (α := NDArray α []) B[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (s := [m + n]) (m.le_add_right i.val)
      (i.natAdd m).isLt (A.hstack C) ((0 : NDArray α [n, m]).hstack B)
  have hcell :=
    GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray (m.le_add_right j.val)
      (j.natAdd m).isLt (0 : NDArray α [n, m]) B i
  have hj := (j.natAdd m).isLt
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : NDArray α [m + n] =>
        id (α := NDArray α []) (t[(j.natAdd m : ℕ)]'hj))
      hrow
  simp only [id, Nat.add_sub_cancel_left] at hget
  simpa [GetElem.getElem, Fin.val_natAdd] using hget.trans hcell

/--
Determinant of a block-upper-triangular tensor:
`det [A C; 0 B] = det A * det B`.
-/
@[path]
private lemma triu
  [CommRing α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [m, n]) :
-- imply
  id (α := Tensor α []) (Tensor.vstack (A.hstack C) ((0 : Tensor α [n, m]).hstack B)).det =
    id (α := Tensor α []) A.det * id (α := Tensor α []) B.det := by
-- proof
  let T := Tensor.vstack (A.hstack C) ((0 : Tensor α [n, m]).hstack B)
  apply Eq.trans (congrArg (id (α := Tensor α [])) (Det.eq.DetToMatrix T))
  have hT :
    T.toMatrix =
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks A.toMatrix C.toMatrix 0 B.toMatrix)) := by
    ext i j
    simp [T, Tensor.toMatrix, Matrix.reindex, Matrix.submatrix]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    ·
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      ·
        simp [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁, Tensor.toMatrix]
        simpa [GetElem.getElem, id] using get_blockUpper_castAdd_castAdd A B C i j
      ·
        simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₁₂, Tensor.toMatrix]
        simpa [GetElem.getElem, id] using get_blockUpper_castAdd_natAdd A B C i j
    ·
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      ·
        simp [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
          Matrix.fromBlocks_apply₂₁]
        simpa [GetElem.getElem, id] using get_blockUpper_natAdd_castAdd A B C i j
      ·
        simp [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, Tensor.toMatrix]
        simpa [GetElem.getElem, id] using get_blockUpper_natAdd_natAdd A B C i j
  rw [hT, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  rw [← Det.eq.DetToMatrix A, ← Det.eq.DetToMatrix B]
  simp only [id]
  erw [Tensor.Mul]
  rfl

@[path]
private lemma ndarray_triu
  [CommRing α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [m, n]) :
-- imply
  id (α := NDArray α []) (NDArray.vstack (A.hstack C) ((0 : NDArray α [n, m]).hstack B)).det =
    id (α := NDArray α []) A.det * id (α := NDArray α []) B.det := by
-- proof
  let T := NDArray.vstack (A.hstack C) ((0 : NDArray α [n, m]).hstack B)
  apply Eq.trans (congrArg (id (α := NDArray α [])) (Det.eq.DetToMatrix.ndarray T))
  have hget : ∀ {a b : ℕ} (Z : NDArray α [a, b]) (i : Fin a) (j : Fin b), Z[i][j] = Z.toMatrix i j := by
    intro a b Z i j
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp [NDArray.toMatrix, GetElem.getElem, NDArray.get, NDArray.toVector, List.tail_cons,
      List.prod_cons, List.prod_nil]
  have hT :
    T.toMatrix =
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks A.toMatrix C.toMatrix 0 B.toMatrix)) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    ·
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      ·
        simp only [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
        rw [← hget T (i.castAdd n) (j.castAdd n), ← hget A i j]
        simpa [id] using ndarray_get_blockUpper_castAdd_castAdd A B C i j
      ·
        simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₁₂]
        rw [← hget T (i.castAdd n) (j.natAdd m), ← hget C i j]
        simpa [id] using ndarray_get_blockUpper_castAdd_natAdd A B C i j
    ·
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      ·
        simp only [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
          Matrix.fromBlocks_apply₂₁]
        rw [← hget T (i.natAdd m) (j.castAdd n)]
        simpa [id] using ndarray_get_blockUpper_natAdd_castAdd A B C i j
      ·
        simp only [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
        rw [← hget T (i.natAdd m) (j.natAdd m), ← hget B i j]
        simpa [id] using ndarray_get_blockUpper_natAdd_natAdd A B C i j
  rw [hT, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  rw [← Det.eq.DetToMatrix.ndarray A, ← Det.eq.DetToMatrix.ndarray B]
  simp only [id]
  erw [Tensor.Mul.ndarray]
  rfl

private lemma get_blockLower_castAdd_castAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [n, m])
  (i j : Fin m) :
-- imply
  id (α := Tensor α [])
    (Tensor.vstack (A.hstack (0 : Tensor α [m, n])) (C.hstack B))[i.castAdd n][j.castAdd n] =
    id (α := Tensor α []) A[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get.of.Lt (s := [m + n]) i.isLt (A.hstack (0 : Tensor α [m, n]))
      (C.hstack B)
  have hcell := GetHstack.eq.Get.of.Lt j.isLt A (0 : Tensor α [m, n]) i
  have hj : (j : ℕ) < m + n := by omega
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : Tensor α [m + n] =>
        id (α := Tensor α []) (t[(j : ℕ)]'hj))
      hrow
  simp only [id] at hget
  simpa [GetElem.getElem] using hget.trans hcell

private lemma ndarray_get_blockLower_castAdd_castAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [n, m])
  (i j : Fin m) :
-- imply
  id (α := NDArray α [])
    (NDArray.vstack (A.hstack (0 : NDArray α [m, n])) (C.hstack B))[i.castAdd n][j.castAdd n] =
    id (α := NDArray α []) A[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get.of.Lt.ndarray (s := [m + n]) i.isLt (A.hstack (0 : NDArray α [m, n]))
      (C.hstack B)
  have hcell := GetHstack.eq.Get.of.Lt.ndarray j.isLt A (0 : NDArray α [m, n]) i
  have hj : (j : ℕ) < m + n := by omega
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : NDArray α [m + n] =>
        id (α := NDArray α []) (t[(j : ℕ)]'hj))
      hrow
  simp only [id] at hget
  simpa [GetElem.getElem] using hget.trans hcell

private lemma get_blockLower_castAdd_natAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [n, m])
  (i : Fin m)
  (j : Fin n) :
-- imply
  id (α := Tensor α [])
    (Tensor.vstack (A.hstack (0 : Tensor α [m, n])) (C.hstack B))[i.castAdd n][j.natAdd m] =
    0 := by
-- proof
  have hrow :=
    GetAppend.eq.Get.of.Lt (s := [m + n]) i.isLt (A.hstack (0 : Tensor α [m, n]))
      (C.hstack B)
  have hcell :=
    GetHstack.eq.Get_Sub.of.GtAdd.Ge (m.le_add_right j.val)
      (j.natAdd m).isLt A (0 : Tensor α [m, n]) i
  have hz := EqGet0_0.fin (α := α) (s := [m, n]) ⟨(i : ℕ), i.isLt⟩
  have hz' := EqGet0_0.fin (α := α) (s := [n]) ⟨(j : ℕ), j.isLt⟩
  have hj := (j.natAdd m).isLt
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : Tensor α [m + n] =>
        id (α := Tensor α []) (t[(j.natAdd m : ℕ)]'hj))
      hrow
  simp only [id, Fin.val_natAdd] at hget
  apply Eq.trans hget
  apply Eq.trans hcell
  simp [GetElem.getElem] at hz hz' ⊢
  rwa [hz]

private lemma ndarray_get_blockLower_castAdd_natAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [n, m])
  (i : Fin m)
  (j : Fin n) :
-- imply
  id (α := NDArray α [])
    (NDArray.vstack (A.hstack (0 : NDArray α [m, n])) (C.hstack B))[i.castAdd n][j.natAdd m] =
    0 := by
-- proof
  have hrow :=
    GetAppend.eq.Get.of.Lt.ndarray (s := [m + n]) i.isLt (A.hstack (0 : NDArray α [m, n]))
      (C.hstack B)
  have hcell :=
    GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray (m.le_add_right j.val)
      (j.natAdd m).isLt A (0 : NDArray α [m, n]) i
  have hz := EqGet0_0.ndarray (α := α) (s := [m, n]) ⟨(i : ℕ), i.isLt⟩
  have hz' := EqGet0_0.ndarray (α := α) (s := [n]) ⟨(j : ℕ), j.isLt⟩
  have hj := (j.natAdd m).isLt
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : NDArray α [m + n] =>
        id (α := NDArray α []) (t[(j.natAdd m : ℕ)]'hj))
      hrow
  simp only [id, Fin.val_natAdd] at hget
  apply Eq.trans hget
  apply Eq.trans hcell
  simp [GetElem.getElem] at hz hz' ⊢
  rwa [hz]

private lemma get_blockLower_natAdd_castAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [n, m])
  (i : Fin n)
  (j : Fin m) :
-- imply
  id (α := Tensor α [])
    (Tensor.vstack (A.hstack (0 : Tensor α [m, n])) (C.hstack B))[i.natAdd m][j.castAdd n] =
    id (α := Tensor α []) C[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get_Sub.of.GtAdd.Ge (s := [m + n]) (m.le_add_right i.val)
      (i.natAdd m).isLt (A.hstack (0 : Tensor α [m, n])) (C.hstack B)
  have hcell := GetHstack.eq.Get.of.Lt j.isLt C B i
  have hj : (j : ℕ) < m + n := by omega
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : Tensor α [m + n] =>
        id (α := Tensor α []) (t[(j : ℕ)]'hj))
      hrow
  simp only [id, Nat.add_sub_cancel_left] at hget
  simpa [GetElem.getElem] using hget.trans hcell

private lemma ndarray_get_blockLower_natAdd_castAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [n, m])
  (i : Fin n)
  (j : Fin m) :
-- imply
  id (α := NDArray α [])
    (NDArray.vstack (A.hstack (0 : NDArray α [m, n])) (C.hstack B))[i.natAdd m][j.castAdd n] =
    id (α := NDArray α []) C[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (s := [m + n]) (m.le_add_right i.val)
      (i.natAdd m).isLt (A.hstack (0 : NDArray α [m, n])) (C.hstack B)
  have hcell := GetHstack.eq.Get.of.Lt.ndarray j.isLt C B i
  have hj : (j : ℕ) < m + n := by omega
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : NDArray α [m + n] =>
        id (α := NDArray α []) (t[(j : ℕ)]'hj))
      hrow
  simp only [id, Nat.add_sub_cancel_left] at hget
  simpa [GetElem.getElem] using hget.trans hcell

private lemma get_blockLower_natAdd_natAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [n, m])
  (i j : Fin n) :
-- imply
  id (α := Tensor α [])
    (Tensor.vstack (A.hstack (0 : Tensor α [m, n])) (C.hstack B))[i.natAdd m][j.natAdd m] =
    id (α := Tensor α []) B[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get_Sub.of.GtAdd.Ge (s := [m + n]) (m.le_add_right i.val)
      (i.natAdd m).isLt (A.hstack (0 : Tensor α [m, n])) (C.hstack B)
  have hcell :=
    GetHstack.eq.Get_Sub.of.GtAdd.Ge (m.le_add_right j.val)
      (j.natAdd m).isLt C B i
  have hj := (j.natAdd m).isLt
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : Tensor α [m + n] =>
        id (α := Tensor α []) (t[(j.natAdd m : ℕ)]'hj))
      hrow
  simp only [id, Nat.add_sub_cancel_left] at hget
  simpa [GetElem.getElem, Fin.val_natAdd] using hget.trans hcell

private lemma ndarray_get_blockLower_natAdd_natAdd
  [AddCommMonoid α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [n, m])
  (i j : Fin n) :
-- imply
  id (α := NDArray α [])
    (NDArray.vstack (A.hstack (0 : NDArray α [m, n])) (C.hstack B))[i.natAdd m][j.natAdd m] =
    id (α := NDArray α []) B[i][j] := by
-- proof
  have hrow :=
    GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (s := [m + n]) (m.le_add_right i.val)
      (i.natAdd m).isLt (A.hstack (0 : NDArray α [m, n])) (C.hstack B)
  have hcell :=
    GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray (m.le_add_right j.val)
      (j.natAdd m).isLt C B i
  have hj := (j.natAdd m).isLt
  simp only [id] at hcell ⊢
  have hget :=
    congrArg
      (fun t : NDArray α [m + n] =>
        id (α := NDArray α []) (t[(j.natAdd m : ℕ)]'hj))
      hrow
  simp only [id, Nat.add_sub_cancel_left] at hget
  simpa [GetElem.getElem, Fin.val_natAdd] using hget.trans hcell

/--
Determinant of a block-lower-triangular tensor:
`det [A 0; C B] = det A * det B`.
-/
@[path]
private lemma main
  [CommRing α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [n, m]) :
-- imply
  id (α := Tensor α []) (Tensor.vstack (A.hstack (0 : Tensor α [m, n])) (C.hstack B)).det =
    id (α := Tensor α []) A.det * id (α := Tensor α []) B.det := by
-- proof
  let T := Tensor.vstack (A.hstack (0 : Tensor α [m, n])) (C.hstack B)
  apply Eq.trans (congrArg (id (α := Tensor α [])) (Det.eq.DetToMatrix T))
  have hT :
    T.toMatrix =
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks A.toMatrix 0 C.toMatrix B.toMatrix)) := by
    ext i j
    simp [T, Tensor.toMatrix, Matrix.reindex, Matrix.submatrix]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    ·
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      ·
        simp [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁, Tensor.toMatrix]
        simpa [GetElem.getElem, id] using get_blockLower_castAdd_castAdd A B C i j
      ·
        simp [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₁₂]
        simpa [GetElem.getElem, id] using get_blockLower_castAdd_natAdd A B C i j
    ·
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      ·
        simp [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
          Matrix.fromBlocks_apply₂₁, Tensor.toMatrix]
        simpa [GetElem.getElem, id] using get_blockLower_natAdd_castAdd A B C i j
      ·
        simp [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂, Tensor.toMatrix]
        simpa [GetElem.getElem, id] using get_blockLower_natAdd_natAdd A B C i j
  rw [hT, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  rw [← Det.eq.DetToMatrix A, ← Det.eq.DetToMatrix B]
  simp only [id]
  erw [Tensor.Mul]
  rfl

@[path]
private lemma ndarray
  [CommRing α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [n, m]) :
-- imply
  id (α := NDArray α []) (NDArray.vstack (A.hstack (0 : NDArray α [m, n])) (C.hstack B)).det =
    id (α := NDArray α []) A.det * id (α := NDArray α []) B.det := by
-- proof
  let T := NDArray.vstack (A.hstack (0 : NDArray α [m, n])) (C.hstack B)
  apply Eq.trans (congrArg (id (α := NDArray α [])) (Det.eq.DetToMatrix.ndarray T))
  have hget : ∀ {a b : ℕ} (Z : NDArray α [a, b]) (i : Fin a) (j : Fin b), Z[i][j] = Z.toMatrix i j := by
    intro a b Z i j
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp [NDArray.toMatrix, GetElem.getElem, NDArray.get, NDArray.toVector, List.tail_cons,
      List.prod_cons, List.prod_nil]
  have hT :
    T.toMatrix =
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks A.toMatrix 0 C.toMatrix B.toMatrix)) := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    ·
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      ·
        simp only [finSumFinEquiv_symm_apply_castAdd, Matrix.fromBlocks_apply₁₁]
        rw [← hget T (i.castAdd n) (j.castAdd n), ← hget A i j]
        simpa [id] using ndarray_get_blockLower_castAdd_castAdd A B C i j
      ·
        simp only [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
          Matrix.fromBlocks_apply₁₂]
        rw [← hget T (i.castAdd n) (j.natAdd m)]
        simpa [id] using ndarray_get_blockLower_castAdd_natAdd A B C i j
    ·
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      ·
        simp only [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_castAdd,
          Matrix.fromBlocks_apply₂₁]
        rw [← hget T (i.natAdd m) (j.castAdd n), ← hget C i j]
        simpa [id] using ndarray_get_blockLower_natAdd_castAdd A B C i j
      ·
        simp only [finSumFinEquiv_symm_apply_natAdd, Matrix.fromBlocks_apply₂₂]
        rw [← hget T (i.natAdd m) (j.natAdd m), ← hget B i j]
        simpa [id] using ndarray_get_blockLower_natAdd_natAdd A B C i j
  rw [hT, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]
  rw [← Det.eq.DetToMatrix.ndarray A, ← Det.eq.DetToMatrix.ndarray B]
  simp only [id]
  erw [Tensor.Mul.ndarray]
  rfl


-- created on 2026-09-07
-- updated on 2026-12-30
