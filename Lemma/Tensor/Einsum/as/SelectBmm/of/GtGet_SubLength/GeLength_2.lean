import Lemma.Nat.EqMax.of.Lt
import Lemma.Tensor.ResizeCast.as.Resize.of.Eq
import Lemma.Tensor.SEqBmmS.of.SEq.SEq
import Lemma.Tensor.SEqReshapeS.of.SEq.Eq.Dvd
import Lemma.Tensor.SEqResize.of.Eq_Get
import Lemma.Tensor.SEqSelectS.of.SEq
import Def.Tensor.Tensor_MatmulShape.Tensor
open Bool List Nat Tensor Vector
set_option maxHeartbeats 200000


/--
attribute generated:
- [path](?lemma=Tensor.Einsum.as.SelectBmm.of.GtGet_SubLength.GeLength_2)
- [cast](?lemma=Tensor.Einsum.eq.Cast_SelectBmm.of.GtGet_SubLength.GeLength_2)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s' : s.length ≥ 2)
  (h_n : n < s[s.length - 2])
  (X : Tensor α [n])
  (Y : Tensor α s) :
-- imply
  let batch_size := s.take (s.length - 2)
  let n' := s[s.length - 2]
  let k' := s[s.length - 1]
  let Y' : Tensor α (batch_size ++ [n', k']) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) Y
  let X' : Tensor α [n'] := cast (by simp) (X.resize ⟨0, by grind⟩ n')
  let X' := X'.reshape ((batch_size ++ [1, n'])) (by simp)
  X.einsum Y ≃ (X'.bmm Y').select ⟨s.length - 2, by simp [batch_size]⟩ ⟨0, by grind⟩ := by
-- proof
  unfold einsum
  apply SEq.of.Eq_Cast.Eq
  ·
    simp
    split_ifs with h h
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
        apply SEqReshapeS.of.SEq.Eq.Dvd
        repeat rw [EqMax.of.Lt h_n]
        aesop
      ·
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp [EqMax.of.Lt h_n]
        ·
          rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
        ·
          rw [ResizeCast.eq.Cast_Resize.of.Eq]
          ·
            apply SEqCast.of.SEq.Eq
            ·
              simp [EqMax.of.Lt h_n]
              rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
            ·
              apply SEqResize.of.Eq_Get (i := ⟨(s.take (s.length - 2)).length, by grind⟩)
              grind
          ·
            rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
  ·
    congr
    simp [List.matmul_shape]
    simp [show s ≠ [] by grind]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp [EraseIdx.eq.Append_Drop_Add_1]
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    rw [Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s' : s.length ≥ 2)
  (h_n : n < s[s.length - 2])
  (X : NDArray α [n])
  (Y : NDArray α s) :
-- imply
  let batch_size := s.take (s.length - 2)
  let n' := s[s.length - 2]
  let k' := s[s.length - 1]
  let Y' : NDArray α (batch_size ++ [n', k']) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) Y
  let X' : NDArray α [n'] := cast (by simp) (X.resize ⟨0, by grind⟩ n')
  let X' := X'.reshape ((batch_size ++ [1, n'])) (by simp)
  X.einsum Y ≃ (X'.bmm Y').select ⟨s.length - 2, by simp [batch_size]⟩ ⟨0, by grind⟩ := by
-- proof
  unfold NDArray.einsum
  apply SEq.of.Eq_Cast.Eq
  ·
    simp
    split_ifs with h h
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
        apply SEqReshapeS.of.SEq.Eq.Dvd.ndarray
        repeat rw [EqMax.of.Lt h_n]
        apply Bool.SEq_Cast.of.SEq.Eq
        ·
          rfl
        ·
          apply Bool.SEq.of.Eq
          rfl
      ·
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          simp [EqMax.of.Lt h_n]
        ·
          rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
        ·
          rw [ResizeCast.eq.Cast_Resize.of.Eq.ndarray]
          ·
            apply SEqCast.of.SEq.Eq
            ·
              simp [EqMax.of.Lt h_n]
              rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
            ·
              apply SEqResize.of.Eq_Get.ndarray (i := ⟨(s.take (s.length - 2)).length, by grind⟩)
              grind
          ·
            rw [EqAppendTake__ListGet.of.GeLength_2 (by grind)]
  ·
    congr
    simp [List.matmul_shape]
    simp [show s ≠ [] by grind]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp [EraseIdx.eq.Append_Drop_Add_1]
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    rw [Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]


-- created on 2026-01-07
-- updated on 2026-12-24
