import Lemma.List.InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0
import Lemma.List.Lt0LengthInsertIdx.of.GeLength
import Lemma.Tensor.EqGet0_0
import Lemma.Tensor.EqUnsqueeze0'0
import Lemma.Tensor.GetAppend.eq.Get.of.Lt
import Lemma.Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge
import Lemma.Tensor.GetCast.as.Get.of.Eq.GtLength_0
import Lemma.Tensor.GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0
import Lemma.Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0
import Lemma.Tensor.Resize_0.as.AppendCast_Repeat_0.of.GtLength_0
import Lemma.Tensor.SEq0S.of.Eq
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.GtLength_0
import Lemma.Tensor.UnsqueezeCast.as.Unsqueeze.of.Eq
open Bool List Nat Tensor Vector
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.ResizeUnsqueeze.as.UnsqueezeResize_0.of.Gt_0)
- [comm](?lemma=Tensor.UnsqueezeResize_0.as.ResizeUnsqueeze.of.Gt_0)
- [cast](?lemma=Tensor.ResizeUnsqueeze.eq.Cast_UnsqueezeResize_0.of.Gt_0)
-/
@[path, comm, cast]
private lemma main
  [Zero α]
-- given
  (h_s : d ≤ s.length)
  (h_d : d > 0)
  (X : Tensor α s)
  (n : ℕ) :
-- imply
  (X.unsqueeze d).resize ⟨0, Lt0LengthInsertIdx.of.GeLength h_s 1⟩ n ≃ (X.resize ⟨0, by grind⟩ n).unsqueeze d := by
-- proof
  simp
  apply SEq.of.All_SEqGetS.Eq.GtLength_0
    (by simp [InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s) (by grind) h_d 1])
    (by simp [InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s) (by grind) h_d 1, InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s.set 0 n) (by grind) h_d 1, Set_0.eq.Cons_Tail.of.GtLength_0, TailSet_0.eq.Tail])
  ·
    intro i
    have h_i := i.isLt
    have h_InsertIdx := InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s) (by grind) h_d 1
    simp [h_InsertIdx] at h_i
    conv_lhs => erw [Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0 (by grind)]
    conv_lhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (s' := (s.insertIdx d 1).set 0 n) (i := ⟨i, by simpa [h_InsertIdx, EqAddMulDiv]⟩) (by grind) (by simp [h_InsertIdx, EqAddMulDiv])]
    conv_rhs => erw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by grind) (by grind) (by grind)]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [EqAddMulDiv]
      rw [TailSet_0.eq.Tail]
    ·
      rw [InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s.set 0 n) (by grind) h_d]
      simp
    ·
      conv_rhs => erw [Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0 (by grind)]
      conv_rhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (s' := s.set 0 n) (i := ⟨i, by simp [EqAddMulDiv]; grind⟩) (by grind) (by rw [EqAddMulDiv, Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)])]
      simp
      if h_lt : i < n / s[0] * s[0] then
        rw [Tensor.GetAppend.eq.Get.of.Lt.fin (by simpa [h_InsertIdx])]
        conv_lhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (s' := n / (s.insertIdx d 1)[0]'(by grind) * (s.insertIdx d 1)[0]'(by grind) :: (s.insertIdx d 1).tail) (i := ⟨i, by grind⟩) (by grind) (by simp [h_InsertIdx])]
        conv_rhs => erw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq (by rw [EqAddMulDiv, Set_0.eq.Cons_Tail.of.GtLength_0 (h := by grind)])]
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [h_InsertIdx])
        ·
          congr 1
          simp [TailSet_0.eq.Tail]
        ·
          simp
          rw [Tensor.GetAppend.eq.Get.of.Lt.fin h_lt]
          conv_rhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (s' := (n / s[0] * s[0] :: s.tail)) (i := ⟨i, by grind⟩) (by grind) (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (h := by grind)]; grind)]
          rw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin]
          conv_rhs => erw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (h := by grind)]; grind)]
          apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [h_InsertIdx])
          ·
            simp [TailSet_0.eq.Tail]
          ·
            simp [h_InsertIdx]
            rw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by grind) h_d (Nat.mod_lt i.val (Gt_0.of.GtMul (Nat.zero_lt_of_lt h_lt)))]
            rw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by grind) (by grind)]
            conv_rhs => erw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]; grind)]
            apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [h_InsertIdx]) (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]; grind) (by rfl)
          ·
            grind
      else
        erw [Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge.fin]
        ·
          simp [h_InsertIdx]
          rw [Tensor.EqGet0_0.fin]
          conv_rhs => erw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]; grind)]
          apply SEq_Cast.of.SEq.Eq (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]; grind)
          erw [Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge.fin]
          ·
            rw [Tensor.EqGet0_0.fin]
            conv_rhs => erw [EqUnsqueeze0'0]
            apply Tensor.SEq0S.of.Eq
            grind
          ·
            grind
        ·
          simp [h_InsertIdx]
          grind

@[path, comm, cast]
private lemma ndarray
  [Zero α]
-- given
  (h_s : d ≤ s.length)
  (h_d : d > 0)
  (X : NDArray α s)
  (n : ℕ) :
-- imply
  (X.unsqueeze d).resize ⟨0, Lt0LengthInsertIdx.of.GeLength h_s 1⟩ n ≃ (X.resize ⟨0, by grind⟩ n).unsqueeze d := by
-- proof
  simp
  apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray
    (by simp [InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s) (by grind) h_d 1])
    (by simp [InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s) (by grind) h_d 1, InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s.set 0 n) (by grind) h_d 1, Set_0.eq.Cons_Tail.of.GtLength_0, TailSet_0.eq.Tail])
  ·
    intro i
    have hGetCast := fun {s s' : List ℕ} (h₀ : s.length > 0) (h₁ : s = s')
        {X : NDArray α s} (i : Fin s[0]) =>
      by
        have h' := @GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray α s s' h₀ h₁ X i
        simp only [GetElem.getElem] at h'
        exact h'
    have hGetUnsqueezeCast := fun {d i : ℕ} {s : List ℕ}
        (h_s : s.length > 0) (h : d > 0) (h_i : i < s[0])
        {X : NDArray α s} =>
      by
        have h' := @GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray
          d i s α h_s h h_i X
        simp only [GetElem.getElem] at h'
        exact h'
    have hGetRepeatCast := fun {n : ℕ} {s : List ℕ} {i : ℕ}
        (h_s : s.length > 0) (h_i : n * s[0] > i) {X : NDArray α s} =>
      by
        have h' := @GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
          n s i α h_s h_i X
        simp only [GetElem.getElem] at h'
        exact h'
    have hGetAppendLt := fun {i n : ℕ} {s : List ℕ} {m : ℕ}
        (h : i < n) {A : NDArray α (n :: s)} {B : NDArray α (m :: s)} =>
      by
        have h' := @Tensor.GetAppend.eq.Get.of.Lt.ndarray i n α s m h A B
        simp only [GetElem.getElem] at h'
        exact h'
    have hGetAppendGe := fun {i m n : ℕ} {s : List ℕ}
        {h₀ : i ≥ m} {h₁ : m + n > i}
        {A : NDArray α (m :: s)} {B : NDArray α (n :: s)} =>
      by
        have h' := @Tensor.GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray
          i m n α s h₀ h₁ A B
        simp only [GetElem.getElem] at h'
        exact h'
    have hEqGet0 := fun {s : List ℕ} (i : Fin (NDArray.length (0 : NDArray α s))) =>
      by
        show NDArray.get (0 : NDArray α s) i = 0
        have h' := @Tensor.EqGet0_0.ndarray α s inferInstance i
        simpa only [GetElem.getElem] using h'
    have h_i := i.isLt
    have h_InsertIdx := InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s) (by grind) h_d 1
    simp [h_InsertIdx] at h_i
    conv_lhs => erw [Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0.ndarray (by grind)]
    conv_lhs => erw [hGetCast
      (s' := (s.insertIdx d 1).set 0 n)
      (i := ⟨i, by simpa [h_InsertIdx, EqAddMulDiv]⟩)
      (by grind) (by simp [h_InsertIdx, EqAddMulDiv])]
    conv_rhs => erw [hGetUnsqueezeCast (by grind) (by grind) (by grind)]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
    ·
      simp [EqAddMulDiv]
      rw [TailSet_0.eq.Tail]
    ·
      rw [InsertIdx.eq.Cons_InsertIdxTail.of.Gt_0.GtLength_0 (s := s.set 0 n) (by grind) h_d]
      simp
    ·
      conv_rhs => erw [Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0.ndarray (by grind)]
      conv_rhs => erw [hGetCast (s' := s.set 0 n) (i := ⟨i, by simp [EqAddMulDiv]; grind⟩) (by grind) (by rw [EqAddMulDiv, Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)])]
      simp
      if h_lt : i < n / s[0] * s[0] then
        rw [hGetAppendLt (by simpa [h_InsertIdx])]
        conv_lhs => erw [hGetCast (s' := n / (s.insertIdx d 1)[0]'(by grind) * (s.insertIdx d 1)[0]'(by grind) :: (s.insertIdx d 1).tail) (i := ⟨i, by grind⟩) (by grind) (by simp [h_InsertIdx])]
        conv_rhs => erw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq.ndarray (by rw [EqAddMulDiv, Set_0.eq.Cons_Tail.of.GtLength_0 (h := by grind)])]
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [h_InsertIdx])
        ·
          congr 1
          simp [TailSet_0.eq.Tail]
        ·
          simp
          rw [hGetAppendLt h_lt]
          conv_rhs => erw [hGetCast (s' := (n / s[0] * s[0] :: s.tail)) (i := ⟨i, by grind⟩) (by grind) (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (h := by grind)]; grind)]
          rw [hGetRepeatCast]
          conv_rhs => erw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq.ndarray (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (h := by grind)]; grind)]
          apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [h_InsertIdx])
          ·
            simp [TailSet_0.eq.Tail]
          ·
            simp [h_InsertIdx]
            rw [hGetUnsqueezeCast (by grind) h_d (Nat.mod_lt i.val (Gt_0.of.GtMul (Nat.zero_lt_of_lt h_lt)))]
            rw [hGetRepeatCast (by grind) (by grind)]
            conv_rhs => erw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq.ndarray (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]; grind)]
            apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp [h_InsertIdx]) (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]; grind) (by rfl)
          ·
            grind
      else
        erw [hGetAppendGe]
        ·
          simp [h_InsertIdx]
          rw [hEqGet0]
          conv_rhs => erw [UnsqueezeCast.eq.Cast_Unsqueeze.of.Eq.ndarray (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]; grind)]
          apply SEq_Cast.of.SEq.Eq (by rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]; grind)
          erw [hGetAppendGe]
          ·
            rw [hEqGet0]
            conv_rhs => erw [EqUnsqueeze0'0.ndarray]
            apply Tensor.SEq0S.of.Eq.ndarray
            grind
          ·
            grind
        ·
          simp [h_InsertIdx]
          grind


-- created on 2026-07-13
-- updated on 2026-12-24
