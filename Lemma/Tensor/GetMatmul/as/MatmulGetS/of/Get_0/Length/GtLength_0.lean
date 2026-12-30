import Lemma.Tensor.GetMatmul.as.MatmulCastS_Get.of.Eq.Length.GtLength_0
open List Tensor
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.GetMatmul.as.MatmulGetS.of.Get_0.Length.GtLength_0)
- [fin](?lemma=Tensor.GetMatmul.as.MatmulGetS.of.Get_0.Length.GtLength_0.fin)
- [cast](?lemma=Tensor.GetMatmul.eq.Cast_MatmulGetS.of.Get_0.Length.GtLength_0)
- [cast.fin](?lemma=Tensor.GetMatmul.eq.Cast_MatmulGetS.of.Get_0.Length.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_len : s.length = s'.length)
  (h_0 : s[0] = s'[0])
  (X : Tensor α (s ++ [m, k]))
  (Y : Tensor α (s' ++ [k, n]))
  (i : Fin s[0]) :
-- imply
  let i' : Fin s'[0] := i.cast h_0
  have h_s_eq : s = s[0] :: s.tail := (EqConsGet_0Tail.GtLength_0 h_s).symm
  have h_s' : s'.length > 0 := h_len ▸ h_s
  have h_s'_eq : s' = s'[0] :: s'.tail := (EqConsGet_0Tail.GtLength_0 h_s').symm
  have h_X : s ++ [m, k] = s[0] :: s.tail ++ [m, k] := by
    simpa using congrArg (· ++ [m, k]) h_s_eq
  have h_Y : s' ++ [k, n] = s'[0] :: s'.tail ++ [k, n] := by
    simpa using congrArg (· ++ [k, n]) h_s'_eq
  let X' := cast (congrArg (Tensor α) h_X) X
  let Y' := cast (congrArg (Tensor α) h_Y) Y
  have h_i : i < (X.matmul Y h_len).length := by
    rw [Length.eq.Get_0.of.GtLength_0 (by grind)]
    simp [List.broadcast_shape]
    grind
  (X.matmul Y h_len)[i]'h_i ≃ X'[i].matmul Y'[i'] (by simp; grind) := by
-- proof
  intros i' h_s_eq h_s' h_s'_eq h_X h_Y X' Y' h_i
  have h_matmul := GetMatmul.as.MatmulCastS_Get.of.Eq.Length.GtLength_0.fin h_s h_len h_0 X Y i
  simp only [X', Y'] at h_matmul ⊢
  apply h_matmul.trans
  simp only [GetElem.getElem]
  apply SEqMatmulS.of.SEq.SEq (by simp; grind)
  ·
    rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (by grind) h_X X i]
    rfl
  ·
    rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (by grind) h_Y Y i']
    rfl

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_len : s.length = s'.length)
  (h_0 : s[0] = s'[0])
  (X : NDArray α (s ++ [m, k]))
  (Y : NDArray α (s' ++ [k, n]))
  (i : Fin s[0]) :
-- imply
  let i' : Fin s'[0] := i.cast h_0
  have h_s_eq : s = s[0] :: s.tail := (EqConsGet_0Tail.GtLength_0 h_s).symm
  have h_s' : s'.length > 0 := h_len ▸ h_s
  have h_s'_eq : s' = s'[0] :: s'.tail := (EqConsGet_0Tail.GtLength_0 h_s').symm
  have h_X : s ++ [m, k] = s[0] :: s.tail ++ [m, k] := by
    simpa using congrArg (· ++ [m, k]) h_s_eq
  have h_Y : s' ++ [k, n] = s'[0] :: s'.tail ++ [k, n] := by
    simpa using congrArg (· ++ [k, n]) h_s'_eq
  let X' := cast (congrArg (NDArray α) h_X) X
  let Y' := cast (congrArg (NDArray α) h_Y) Y
  have h_i : i < (X.matmul Y h_len).length := by
    rw [Length.eq.Get_0.of.GtLength_0.ndarray (by grind) (X.matmul Y h_len)]
    simp [List.broadcast_shape, h_len]
    grind
  (X.matmul Y h_len)[i]'h_i ≃ X'[i].matmul Y'[i'] (by simp; grind) := by
-- proof
  intros i' h_s_eq h_s' h_s'_eq h_X h_Y X' Y' h_i
  have h_matmul := GetMatmul.as.MatmulCastS_Get.of.Eq.Length.GtLength_0.ndarray h_s h_len h_0 X Y i
  simp only [X', Y'] at h_matmul ⊢
  apply h_matmul.trans
  simp only [GetElem.getElem]
  apply SEqMatmulS.of.SEq.SEq.ndarray (by simp; grind)
  ·
    have hcx := @GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right (s[0] :: s.tail ++ [m, k]) α (s ++ [m, k]) (by grind) h_X X i
    simp only [GetElem.getElem] at hcx
    rw [hcx]
    apply Bool.SEq.of.Eq
    rfl
  ·
    have hcy := @GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right (s'[0] :: s'.tail ++ [k, n]) α (s' ++ [k, n]) (by grind) h_Y Y i'
    simp only [GetElem.getElem] at hcy
    rw [hcy]
    apply Bool.SEq.of.Eq
    rfl


-- created on 2026-07-19
-- updated on 2026-12-26
