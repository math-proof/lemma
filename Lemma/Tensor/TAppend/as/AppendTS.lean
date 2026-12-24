import Lemma.List.EqSwap_0'1
import Lemma.Tensor.GetAppend.eq.Get.of.Lt
import Lemma.Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge
import Lemma.Tensor.EqGetT
open Bool List Tensor
set_option maxHeartbeats 200000


@[path]
private lemma main
-- given
  (A : Tensor α [n, d])
  (B : Tensor α [m, d]) :
-- imply
  let AT : Tensor α ([d] ++ n :: []) := cast (congrArg (Tensor α) (EqSwap_0'1 n d)) Aᵀ
  let BT : Tensor α ([d] ++ m :: []) := cast (congrArg (Tensor α) (EqSwap_0'1 m d)) Bᵀ
  (Tensor.vstack A B)ᵀ ≃ AT ++ BT := by
-- proof
  extract_lets AT BT
  apply (SEq_Cast.of.Eq (EqSwap_0'1 (n + m) d) (Tensor.vstack A B)ᵀ).trans
  apply SEq.of.Eq
  apply Eq.of.All_EqGetS
  intro i
  apply Eq.of.All_EqGetS
  intro j
  apply Eq.of.SEq
  have hL :=
    GetCast.as.Get.of.Eq.GtLength_0.right.fin
      (s' := [d, n + m])
      (by simp)
      (EqSwap_0'1 (n + m) d)
      (Tensor.vstack A B)ᵀ
      i
  have hLj :=
    SEqGetS.of.SEq.GtLength (i := (j : ℕ))
      (h₀ := by simp [Tensor.length])
      hL
  have hT := EqGetT.fin (Tensor.vstack A B) (i := j) (j := i)
  refine hLj.trans ((SEq.of.Eq hT).trans ?_)
  if hj : (j : ℕ) < n then
    have hAj := GetAppend.eq.Get.of.Lt (A := A) (B := B) hj
    have hATj :=
      GetCast.as.Get.of.Eq.GtLength_0.right.fin
        (s' := [d, n])
        (by simp)
        (EqSwap_0'1 n d)
        Aᵀ
        i
    have hATjj :=
      SEqGetS.of.SEq.GtLength (i := (j : ℕ))
        (h₀ := by
          simp [Tensor.length]
          exact hj)
        hATj
    have hTA := EqGetT.fin A (i := ⟨j, hj⟩) (j := i)
    refine (SEq.of.Eq (congrArg (fun t => t[i]) hAj)).trans ?_
    refine (SEq.of.Eq hTA.symm).trans ?_
    refine hATjj.symm.trans ?_
    exact SEq.of.Eq (GetAppend.eq.Get.of.Lt.batch hj AT BT i).symm
  else
    have hBj := GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := A) (B := B) (by omega) j.isLt
    have hBTj :=
      GetCast.as.Get.of.Eq.GtLength_0.right.fin
        (s' := [d, m])
        (by simp)
        (EqSwap_0'1 m d)
        Bᵀ
        i
    have hBTjj :=
      SEqGetS.of.SEq.GtLength (i := (j : ℕ) - n)
        (h₀ := by
          simp [Tensor.length]
          omega)
        hBTj
    have hTB := EqGetT.fin B (i := ⟨(j : ℕ) - n, by omega⟩) (j := i)
    refine (SEq.of.Eq (congrArg (fun t => t[i]) hBj)).trans ?_
    refine (SEq.of.Eq hTB.symm).trans ?_
    refine hBTjj.symm.trans ?_
    have hget :=
      GetAppend.eq.Get_Sub.of.GtAdd.Ge.batch (by omega) j.isLt AT BT i
    extract_lets h_j at hget
    exact SEq.of.Eq hget.symm

@[path]
private lemma ndarray
-- given
  (A : NDArray α [n, d])
  (B : NDArray α [m, d]) :
-- imply
  let AT : NDArray α ([d] ++ n :: []) := cast (congrArg (NDArray α) (EqSwap_0'1 n d)) A.T
  let BT : NDArray α ([d] ++ m :: []) := cast (congrArg (NDArray α) (EqSwap_0'1 m d)) B.T
  (NDArray.vstack A B).T ≃ AT ++ BT := by
-- proof
  extract_lets AT BT
  apply (SEq_Cast.of.Eq (EqSwap_0'1 (n + m) d) (NDArray.vstack A B).T).trans
  apply SEq.of.Eq
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  apply Eq.of.SEq
  have hL :=
    GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
      (s' := [d, n + m])
      (by simp)
      (EqSwap_0'1 (n + m) d)
      (NDArray.vstack A B).T
      i
  have hLj :=
    SEqGetS.of.SEq.GtLength.ndarray (i := (j : ℕ))
      (h₀ := by simp [NDArray.length])
      hL
  have hT := EqGetT.ndarray (NDArray.vstack A B) (i := j) (j := i)
  refine hLj.trans ((SEq.of.Eq hT).trans ?_)
  if hj : (j : ℕ) < n then
    have hAj := GetAppend.eq.Get.of.Lt.ndarray (A := A) (B := B) hj
    have hATj :=
      GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
        (s' := [d, n])
        (by simp)
        (EqSwap_0'1 n d)
        A.T
        i
    have hATjj :=
      SEqGetS.of.SEq.GtLength.ndarray (i := (j : ℕ))
        (h₀ := by
          simp [NDArray.length]
          exact hj)
        hATj
    have hTA := EqGetT.ndarray A (i := ⟨j, hj⟩) (j := i)
    refine (SEq.of.Eq (congrArg (fun t => t[i]) hAj)).trans ?_
    refine (SEq.of.Eq hTA.symm).trans ?_
    refine hATjj.symm.trans ?_
    exact SEq.of.Eq (GetAppend.eq.Get.of.Lt.ndarray_batch hj AT BT i).symm
  else
    have hBj := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A) (B := B) (by omega) j.isLt
    have hBTj :=
      GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
        (s' := [d, m])
        (by simp)
        (EqSwap_0'1 m d)
        B.T
        i
    have hBTjj :=
      SEqGetS.of.SEq.GtLength.ndarray (i := (j : ℕ) - n)
        (h₀ := by
          simp [NDArray.length]
          omega)
        hBTj
    have hTB := EqGetT.ndarray B (i := ⟨(j : ℕ) - n, by omega⟩) (j := i)
    refine (SEq.of.Eq (congrArg (fun t => t[i]) hBj)).trans ?_
    refine (SEq.of.Eq hTB.symm).trans ?_
    refine hBTjj.symm.trans ?_
    have hget :=
      GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray_batch (by omega) j.isLt AT BT i
    extract_lets h_j at hget
    exact SEq.of.Eq hget.symm


-- created on 2026-08-19
-- updated on 2026-12-24
