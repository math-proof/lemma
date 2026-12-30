import Lemma.Nat.EqMax.of.Gt
import Lemma.Tensor.SEqBmmS.of.SEq.SEq
import Lemma.Tensor.SEqReshapeS.of.SEq.Eq.Dvd
import Lemma.Tensor.SEqResize_0.of.Eq_Get_0.GtLength_0
import Lemma.Tensor.SEqSelectS.of.SEq
import Def.Tensor.Tensor_MatmulShape.Tensor
open Bool List Nat Tensor Vector
set_option maxHeartbeats 200000


/--
attribute generated:
- [path](?lemma=Tensor.Einsum.as.SelectBmm.of.Gt_Get_SubLength.GeLength_2)
- [cast](?lemma=Tensor.Einsum.eq.Cast_SelectBmm.of.Gt_Get_SubLength.GeLength_2)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (h_n : n > s[s.length - 2])
  (X : Tensor α [n])
  (Y : Tensor α s) :
-- imply
  let batch_size := s.take (s.length - 2)
  let n' := s[s.length - 2]
  let k' := s[s.length - 1]
  let Y' : Tensor α (batch_size ++ [n', k']) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) Y
  let Y' : Tensor α (batch_size ++ [n, k']) := cast (by simp) (Y'.resize ⟨batch_size.length, by grind⟩ n)
  let X' := X.reshape ((batch_size ++ [1, n])) (by simp)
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
        ·
          rw [EqMax.of.Gt h_n]
        ·
          apply SEqResize_0.of.Eq_Get_0.GtLength_0
          ·
            rw [EqMax.of.Gt h_n]
            grind
          ·
            grind
      ·
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          rw [EqMax.of.Gt h_n]
          simp
        ·
          simp
        ·
          rw [EqMax.of.Gt h_n]
  ·
    simp [List.matmul_shape]
    have h_s0 : s ≠ [] := by
      intro h_empty
      rw [h_empty] at h_s
      simp at h_s
    simp [h_s0]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp [EraseIdx.eq.Append_Drop_Add_1]
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    rw [Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (h_n : n > s[s.length - 2])
  (X : NDArray α [n])
  (Y : NDArray α s) :
-- imply
  let batch_size := s.take (s.length - 2)
  let n' := s[s.length - 2]
  let k' := s[s.length - 1]
  let Y' : NDArray α (batch_size ++ [n', k']) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) Y
  let Y' : NDArray α (batch_size ++ [n, k']) := cast (by simp) (Y'.resize ⟨batch_size.length, by grind⟩ n)
  let X' := X.reshape ((batch_size ++ [1, n])) (by simp)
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
        ·
          rw [EqMax.of.Gt h_n]
        ·
          apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray
          ·
            rw [EqMax.of.Gt h_n]
            grind
          ·
            grind
      ·
        apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq
        ·
          rw [EqMax.of.Gt h_n]
          simp
        ·
          simp
        ·
          rw [EqMax.of.Gt h_n]
  ·
    simp [List.matmul_shape]
    have h_s0 : s ≠ [] := by
      intro h_empty
      rw [h_empty] at h_s
      simp at h_s
    simp [h_s0]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp [EraseIdx.eq.Append_Drop_Add_1]
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    rw [Drop_SubLength_1.eq.Get_SubLength_1.GtLength_0 (by omega)]


-- created on 2026-01-06
-- updated on 2026-12-24
