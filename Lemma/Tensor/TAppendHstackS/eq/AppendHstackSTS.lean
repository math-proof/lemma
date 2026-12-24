import Lemma.Tensor.GetHstack.eq.Get.of.Lt
import Lemma.Tensor.GetHstack.eq.Get_Sub.of.GtAdd.Ge
import Lemma.Tensor.EqGetT
open Tensor
set_option maxHeartbeats 900000


/--
attribute generated:
- [path](?lemma=Tensor.TAppendHstackS.eq.AppendHstackSTS)
- [comm](?lemma=Tensor.AppendHstackSTS.eq.TAppendHstackS)
-/
@[path, comm]
private lemma main
-- given
  (A : Tensor α [n, p])
  (B : Tensor α [n, q])
  (C : Tensor α [m, p])
  (D : Tensor α [m, q]) :
-- imply
  (Tensor.vstack (A.hstack B) (C.hstack D))ᵀ =
    Tensor.vstack (Aᵀ.hstack Cᵀ) (Bᵀ.hstack Dᵀ) := by
-- proof
  let M : Tensor α [n + m, p + q] := Tensor.vstack (A.hstack B) (C.hstack D)
  change Mᵀ = Tensor.vstack (Aᵀ.hstack Cᵀ) (Bᵀ.hstack Dᵀ)
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.All_EqGetS.fin
  intro j
  have hi_pq : (i : ℕ) < p + q := i.isLt
  have hj_nm : (j : ℕ) < n + m := j.isLt
  conv_lhs =>
    erw [EqGetT.fin]
  if hi : (i : ℕ) < p then
    if hj : (j : ℕ) < n then
      have hrow := GetAppend.eq.Get.of.Lt (A := A.hstack B) (B := C.hstack D) hj
      have hcell := GetHstack.eq.Get.of.Lt (A := A) (B := B) (i := ⟨j, hj⟩) hi
      have hT := EqGetT.fin A (i := ⟨j, hj⟩) (j := ⟨i, hi⟩)
      have hRrow := GetAppend.eq.Get.of.Lt (A := Aᵀ.hstack Cᵀ) (B := Bᵀ.hstack Dᵀ) hi
      have hRcell := GetHstack.eq.Get.of.Lt (A := Aᵀ) (B := Cᵀ) (i := ⟨i, hi⟩) hj
      refine (congrArg (fun t : Tensor α [p + q] => t[i]) hrow).trans ?_
      refine hcell.trans (hT.symm.trans ?_)
      refine hRcell.symm.trans ?_
      exact congrArg (fun t : Tensor α [n + m] => t[j]) hRrow.symm
    else
      have hjn : (j : ℕ) - n < m := Nat.sub_lt_left_of_lt_add (le_of_not_gt hj) hj_nm
      have hrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := A.hstack B) (B := C.hstack D) (le_of_not_gt hj) hj_nm
      have hcell := GetHstack.eq.Get.of.Lt (A := C) (B := D) (i := ⟨(j : ℕ) - n, hjn⟩) hi
      have hT := EqGetT.fin C (i := ⟨(j : ℕ) - n, hjn⟩) (j := ⟨i, hi⟩)
      have hRrow := GetAppend.eq.Get.of.Lt (A := Aᵀ.hstack Cᵀ) (B := Bᵀ.hstack Dᵀ) hi
      have hRcell := GetHstack.eq.Get_Sub.of.GtAdd.Ge (A := Aᵀ) (B := Cᵀ) (i := ⟨i, hi⟩) (le_of_not_gt hj) hj_nm
      refine (congrArg (fun t : Tensor α [p + q] => t[i]) hrow).trans ?_
      refine hcell.trans (hT.symm.trans ?_)
      refine hRcell.symm.trans ?_
      exact congrArg (fun t : Tensor α [n + m] => t[j]) hRrow.symm
  else
    have hip : (i : ℕ) - p < q := Nat.sub_lt_left_of_lt_add (le_of_not_gt hi) hi_pq
    if hj : (j : ℕ) < n then
      have hrow := GetAppend.eq.Get.of.Lt (A := A.hstack B) (B := C.hstack D) hj
      have hcell := GetHstack.eq.Get_Sub.of.GtAdd.Ge (A := A) (B := B) (i := ⟨j, hj⟩) (le_of_not_gt hi) hi_pq
      have hT := EqGetT.fin B (i := ⟨j, hj⟩) (j := ⟨(i : ℕ) - p, hip⟩)
      have hRrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := Aᵀ.hstack Cᵀ) (B := Bᵀ.hstack Dᵀ) (le_of_not_gt hi) hi_pq
      have hRcell := GetHstack.eq.Get.of.Lt (A := Bᵀ) (B := Dᵀ) (i := ⟨(i : ℕ) - p, hip⟩) hj
      refine (congrArg (fun t : Tensor α [p + q] => t[i]) hrow).trans ?_
      refine hcell.trans (hT.symm.trans ?_)
      refine hRcell.symm.trans ?_
      exact congrArg (fun t : Tensor α [n + m] => t[j]) hRrow.symm
    else
      have hjn : (j : ℕ) - n < m := Nat.sub_lt_left_of_lt_add (le_of_not_gt hj) hj_nm
      have hrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := A.hstack B) (B := C.hstack D) (le_of_not_gt hj) hj_nm
      have hcell := GetHstack.eq.Get_Sub.of.GtAdd.Ge (A := C) (B := D) (i := ⟨(j : ℕ) - n, hjn⟩) (le_of_not_gt hi) hi_pq
      have hT := EqGetT.fin D (i := ⟨(j : ℕ) - n, hjn⟩) (j := ⟨(i : ℕ) - p, hip⟩)
      have hRrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := Aᵀ.hstack Cᵀ) (B := Bᵀ.hstack Dᵀ) (le_of_not_gt hi) hi_pq
      have hRcell := GetHstack.eq.Get_Sub.of.GtAdd.Ge (A := Bᵀ) (B := Dᵀ) (i := ⟨(i : ℕ) - p, hip⟩) (le_of_not_gt hj) hj_nm
      refine (congrArg (fun t : Tensor α [p + q] => t[i]) hrow).trans ?_
      refine hcell.trans (hT.symm.trans ?_)
      refine hRcell.symm.trans ?_
      exact congrArg (fun t : Tensor α [n + m] => t[j]) hRrow.symm

@[path, comm]
private lemma ndarray
-- given
  (A : NDArray α [n, p])
  (B : NDArray α [n, q])
  (C : NDArray α [m, p])
  (D : NDArray α [m, q]) :
-- imply
  (NDArray.vstack (A.hstack B) (C.hstack D)).T =
    NDArray.vstack (A.T.hstack C.T) (B.T.hstack D.T) := by
-- proof
  let M : NDArray α [n + m, p + q] := NDArray.vstack (A.hstack B) (C.hstack D)
  change M.T = NDArray.vstack (A.T.hstack C.T) (B.T.hstack D.T)
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  have hi_pq : (i : ℕ) < p + q := i.isLt
  have hj_nm : (j : ℕ) < n + m := j.isLt
  conv_lhs =>
    erw [EqGetT.ndarray]
  if hi : (i : ℕ) < p then
    if hj : (j : ℕ) < n then
      have hrow := GetAppend.eq.Get.of.Lt.ndarray (A := A.hstack B) (B := C.hstack D) hj
      have hcell := GetHstack.eq.Get.of.Lt.ndarray (A := A) (B := B) (i := ⟨j, hj⟩) hi
      have hT := EqGetT.ndarray A (i := ⟨j, hj⟩) (j := ⟨i, hi⟩)
      have hRrow := GetAppend.eq.Get.of.Lt.ndarray (A := A.T.hstack C.T) (B := B.T.hstack D.T) hi
      have hRcell := GetHstack.eq.Get.of.Lt.ndarray (A := A.T) (B := C.T) (i := ⟨i, hi⟩) hj
      refine (congrArg (fun t : NDArray α [p + q] => t[i]) hrow).trans ?_
      refine hcell.trans (hT.symm.trans ?_)
      refine hRcell.symm.trans ?_
      exact congrArg (fun t : NDArray α [n + m] => t[j]) hRrow.symm
    else
      have hjn : (j : ℕ) - n < m := Nat.sub_lt_left_of_lt_add (le_of_not_gt hj) hj_nm
      have hrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A.hstack B) (B := C.hstack D) (le_of_not_gt hj) hj_nm
      have hcell := GetHstack.eq.Get.of.Lt.ndarray (A := C) (B := D) (i := ⟨(j : ℕ) - n, hjn⟩) hi
      have hT := EqGetT.ndarray C (i := ⟨(j : ℕ) - n, hjn⟩) (j := ⟨i, hi⟩)
      have hRrow := GetAppend.eq.Get.of.Lt.ndarray (A := A.T.hstack C.T) (B := B.T.hstack D.T) hi
      have hRcell := GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A.T) (B := C.T) (i := ⟨i, hi⟩) (le_of_not_gt hj) hj_nm
      refine (congrArg (fun t : NDArray α [p + q] => t[i]) hrow).trans ?_
      refine hcell.trans (hT.symm.trans ?_)
      refine hRcell.symm.trans ?_
      exact congrArg (fun t : NDArray α [n + m] => t[j]) hRrow.symm
  else
    have hip : (i : ℕ) - p < q := Nat.sub_lt_left_of_lt_add (le_of_not_gt hi) hi_pq
    if hj : (j : ℕ) < n then
      have hrow := GetAppend.eq.Get.of.Lt.ndarray (A := A.hstack B) (B := C.hstack D) hj
      have hcell := GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A) (B := B) (i := ⟨j, hj⟩) (le_of_not_gt hi) hi_pq
      have hT := EqGetT.ndarray B (i := ⟨j, hj⟩) (j := ⟨(i : ℕ) - p, hip⟩)
      have hRrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A.T.hstack C.T) (B := B.T.hstack D.T) (le_of_not_gt hi) hi_pq
      have hRcell := GetHstack.eq.Get.of.Lt.ndarray (A := B.T) (B := D.T) (i := ⟨(i : ℕ) - p, hip⟩) hj
      refine (congrArg (fun t : NDArray α [p + q] => t[i]) hrow).trans ?_
      refine hcell.trans (hT.symm.trans ?_)
      refine hRcell.symm.trans ?_
      exact congrArg (fun t : NDArray α [n + m] => t[j]) hRrow.symm
    else
      have hjn : (j : ℕ) - n < m := Nat.sub_lt_left_of_lt_add (le_of_not_gt hj) hj_nm
      have hrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A.hstack B) (B := C.hstack D) (le_of_not_gt hj) hj_nm
      have hcell := GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := C) (B := D) (i := ⟨(j : ℕ) - n, hjn⟩) (le_of_not_gt hi) hi_pq
      have hT := EqGetT.ndarray D (i := ⟨(j : ℕ) - n, hjn⟩) (j := ⟨(i : ℕ) - p, hip⟩)
      have hRrow := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A.T.hstack C.T) (B := B.T.hstack D.T) (le_of_not_gt hi) hi_pq
      have hRcell := GetHstack.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := B.T) (B := D.T) (i := ⟨(i : ℕ) - p, hip⟩) (le_of_not_gt hj) hj_nm
      refine (congrArg (fun t : NDArray α [p + q] => t[i]) hrow).trans ?_
      refine hcell.trans (hT.symm.trans ?_)
      refine hRcell.symm.trans ?_
      exact congrArg (fun t : NDArray α [n + m] => t[j]) hRrow.symm


-- created on 2026-09-02
-- updated on 2026-12-24
