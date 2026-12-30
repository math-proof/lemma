import Lemma.Tensor.ResizeCast.as.Resize.of.Eq
import Lemma.Tensor.SEqBmmS.of.SEq.SEq
import Lemma.Tensor.SEqReshapeS.of.SEq.Eq.Dvd
import Lemma.Tensor.SEqResize.of.Eq_Get
import Lemma.Tensor.SEqResize_0.of.Eq_Get_0.GtLength_0
import Lemma.Tensor.SEqSelectS.of.SEq
import Def.Tensor.Tensor_MatmulShape.Tensor
open Bool List Nat Tensor Vector
set_option maxHeartbeats 200000


/--
attribute generated:
- [path](?lemma=Tensor.Einsum.as.SelectBmm.of.EqGet_SubLength_1.GeLength_2)
- [cast](?lemma=Tensor.Einsum.eq.Cast_SelectBmm.of.EqGet_SubLength_1.GeLength_2)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (h_s' : s[s.length - 1] = n')
  (X : Tensor α s)
  (Y : Tensor α [n']) :
-- imply
  let batch_size := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let X' : Tensor α (batch_size ++ [k, n]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) X
  let Y' := Y.reshape ((batch_size ++ [n, 1])) (by simp_all [n])
  X.einsum Y ≃ (X'.bmm Y').select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩ := by
-- proof
  unfold einsum
  apply SEq.of.Eq_Cast.Eq
  ·
    split_ifs with h h h h h
    ·
      grind
    ·
      grind
    ·
      grind
    ·
      grind
    ·
      simp
      apply Eq.of.SEq
      apply SEqSelectS.of.SEq
      apply SEqBmmS.of.SEq.SEq
      ·
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp [h_s']
        ·
          rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
        ·
          rw [ResizeCast.eq.Cast_Resize.of.Eq]
          ·
            apply SEqCast.of.SEq.Eq
            ·
              simp [← h_s']
              rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
              rw [AddSub.eq.Sub_Sub.of.Ge.Ge (by grind) (by grind)]
              simp
            ·
              apply SEqResize.of.Eq_Get (i := ⟨(s.take (s.length - 2)).length + 1, by grind⟩)
              grind
          ·
            rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
      ·
        apply SEqReshapeS.of.SEq.Eq.Dvd
        ·
          rw [← h_s']
          simp
        ·
          apply SEqResize_0.of.Eq_Get_0.GtLength_0
          repeat rw [← h_s']; grind
    ·
      grind
  ·
    simp [List.matmul_shape]
    simp [show s ≠ [] by grind]
    simp [show s.length ≠ 1 by grind]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp [EraseIdx.eq.Append_Drop_Add_1]
    simp [show s.length - 1 - (s.length - 2) = 1 by omega]
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    rw [DropLast.eq.Take_SubLength_1]

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (h_s' : s[s.length - 1] = n')
  (X : NDArray α s)
  (Y : NDArray α [n']) :
-- imply
  let batch_size := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let X' : NDArray α (batch_size ++ [k, n]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) X
  let Y' := Y.reshape ((batch_size ++ [n, 1])) (by simp_all [n])
  X.einsum Y ≃ (X'.bmm Y').select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩ := by
-- proof
  unfold NDArray.einsum
  apply SEq.of.Eq_Cast.Eq
  ·
    split_ifs with h h h h h
    ·
      grind
    ·
      grind
    ·
      grind
    ·
      grind
    ·
      simp
      apply Eq.of.SEq
      apply SEqSelectS.of.SEq.ndarray
      apply SEqBmmS.of.SEq.SEq.ndarray
      ·
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp [h_s']
        ·
          rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
        ·
          rw [ResizeCast.eq.Cast_Resize.of.Eq.ndarray]
          ·
            apply SEqCast.of.SEq.Eq
            ·
              simp [← h_s']
              rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
              rw [AddSub.eq.Sub_Sub.of.Ge.Ge (by grind) (by grind)]
              simp
            ·
              apply SEqResize.of.Eq_Get.ndarray (i := ⟨(s.take (s.length - 2)).length + 1, by grind⟩)
              grind
          ·
            rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
      ·
        apply SEqReshapeS.of.SEq.Eq.Dvd.ndarray
        ·
          rw [← h_s']
          simp
        ·
          apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray
          repeat rw [← h_s']; grind
    ·
      grind
  ·
    simp [List.matmul_shape]
    simp [show s ≠ [] by grind]
    simp [show s.length ≠ 1 by grind]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp [EraseIdx.eq.Append_Drop_Add_1]
    simp [show s.length - 1 - (s.length - 2) = 1 by omega]
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    rw [DropLast.eq.Take_SubLength_1]


-- created on 2026-01-10
-- updated on 2026-12-24
