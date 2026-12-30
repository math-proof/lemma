import Lemma.Tensor.GetMatmul.as.MatmulCastS_Get.of.Length.GtLength_0
import Lemma.Tensor.SEqResizeS.of.SEq.Val.Eq
open Bool List Tensor Vector
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.GetMatmul.as.MatmulGetS.of.Length.GtLength_0)
- [fin](?lemma=Tensor.GetMatmul.as.MatmulGetS.of.Length.GtLength_0.fin)
- [cast](?lemma=Tensor.GetMatmul.eq.Cast_MatmulGetS.of.Length.GtLength_0)
- [cast.fin](?lemma=Tensor.GetMatmul.eq.Cast_MatmulGetS.of.Length.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_len : s.length = s'.length)
  (X : Tensor α (s ++ [m, k]))
  (Y : Tensor α (s' ++ [k, n]))
  (i : Fin (s[0] ⊓ s'[0])) :
-- imply
  have h_X : s ++ [m, k] = (s[0] :: s.tail) ++ [m, k] := by
    simpa using congrArg (· ++ [m, k]) (EqConsGet_0Tail.GtLength_0 h_s).symm
  have h_Y : s' ++ [k, n] = (s'[0] :: s'.tail) ++ [k, n] := by
    simpa using congrArg (· ++ [k, n]) (EqConsGet_0Tail.GtLength_0 (h_len ▸ h_s)).symm
  let X' := cast (congrArg (Tensor α) h_X) X
  let Y' := cast (congrArg (Tensor α) h_Y) Y
  have h_i : i < (X.matmul Y h_len).length := by
    rw [Length.eq.Get_0.of.GtLength_0 (by grind)]
    simp [List.broadcast_shape]
    grind
  have : i < s[0] := by grind
  have : i < s'[0] := by grind
  (X.matmul Y h_len)[i]'h_i ≃ X'[i].matmul Y'[i] (by simp; grind) := by
-- proof
  intros h_X h_Y X' Y' h_i iX iY
  simp only [GetElem.getElem]
  have h_matmul_get := GetMatmul.as.MatmulCastS_Get.of.Length.GtLength_0 h_s h_len X Y ⟨i, by grind⟩
  apply h_matmul_get.trans
  apply SEqMatmulS.of.SEq.SEq (by simp; grind)
  ·
    rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (by grind) h_X X ⟨i, by grind⟩]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [TailSet_0.eq.Tail]; grind) (by grind)
    have h_resize := GetResize_0.as.Get.of.GtLength_0.fin (by grind) X ⟨i, by grind⟩ s'[0]
    simp at h_resize ⊢
    symm
    apply h_resize.symm.trans
    apply SEqGetS.of.SEq.GtLength (by grind)
    apply SEqResizeS.of.SEq.Val.Eq (by grind) (by grind)
    rfl
  ·
    rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (by grind) h_Y Y ⟨i, by grind⟩]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [TailSet_0.eq.Tail]; grind) (by grind)
    have h_resize := GetResize_0.as.Get.of.GtLength_0 (by grind) Y ⟨i, by grind⟩ s[0]
    simp at h_resize
    symm
    apply h_resize.symm.trans
    apply SEqGetS.of.SEq.GtLength (by grind)
    apply SEqResizeS.of.SEq.Val.Eq (by grind) (by grind)
    rfl

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h_s : s.length > 0)
  (h_len : s.length = s'.length)
  (X : NDArray α (s ++ [m, k]))
  (Y : NDArray α (s' ++ [k, n]))
  (i : Fin (s[0] ⊓ s'[0])) :
-- imply
  have h_X : s ++ [m, k] = s[0] :: s.tail ++ [m, k] := by
    simpa using congrArg (· ++ [m, k]) (EqConsGet_0Tail.GtLength_0 h_s).symm
  have h_Y : s' ++ [k, n] = s'[0] :: s'.tail ++ [k, n] := by
    simpa using congrArg (· ++ [k, n]) (EqConsGet_0Tail.GtLength_0 (h_len ▸ h_s)).symm
  let X' := cast (congrArg (NDArray α) h_X) X
  let Y' := cast (congrArg (NDArray α) h_Y) Y
  have h_i : i < (X.matmul Y h_len).length := by
    rw [Length.eq.Get_0.of.GtLength_0.ndarray (by grind) (X.matmul Y h_len)]
    simp [List.broadcast_shape, h_len]
    grind
  have : i < s[0] := by grind
  have : i < s'[0] := by grind
  (X.matmul Y h_len)[i]'h_i ≃ X'[i].matmul Y'[i] (by simp; grind) := by
-- proof
  intros h_X h_Y X' Y' h_i iX iY
  simp only [GetElem.getElem]
  apply (GetMatmul.as.MatmulCastS_Get.of.Length.GtLength_0.ndarray h_s h_len X Y ⟨i, by grind⟩).trans
  apply SEqMatmulS.of.SEq.SEq.ndarray (by simp; grind)
  ·
    have hcx := @GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right (s[0] :: s.tail ++ [m, k]) α (s ++ [m, k]) (by grind) h_X X ⟨i, by grind⟩
    simp only [GetElem.getElem] at hcx
    rw [hcx]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [TailSet_0.eq.Tail]; grind) (by grind)
    have h_resize := GetResize_0.as.Get.of.GtLength_0.ndarray (by grind) X ⟨i, by grind⟩ s'[0]
    simp only [GetElem.getElem] at h_resize
    simp at h_resize ⊢
    symm
    apply h_resize.symm.trans
    apply SEqGetS.of.SEq.GtLength.ndarray (by grind)
    apply SEqResizeS.of.SEq.Val.Eq.ndarray (by grind) (by grind)
    apply SEq.rfl
  ·
    have hcy := @GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray_right (s'[0] :: s'.tail ++ [k, n]) α (s' ++ [k, n]) (by grind) h_Y Y ⟨i, by grind⟩
    simp only [GetElem.getElem] at hcy
    rw [hcy]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [TailSet_0.eq.Tail]; grind) (by grind)
    have h_resize := GetResize_0.as.Get.of.GtLength_0.ndarray (by grind) Y ⟨i, by grind⟩ s[0]
    simp only [GetElem.getElem] at h_resize
    simp at h_resize
    symm
    apply h_resize.symm.trans
    apply SEqGetS.of.SEq.GtLength.ndarray (by grind)
    apply SEqResizeS.of.SEq.Val.Eq.ndarray (by grind) (by grind)
    apply SEq.rfl

#ndarray_fin_providers ndarray


-- created on 2026-07-20
-- updated on 2026-12-26
