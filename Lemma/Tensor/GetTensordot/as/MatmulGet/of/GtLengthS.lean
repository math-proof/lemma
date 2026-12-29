import Lemma.Tensor.Tensordot.as.Matmul.of.GtLengthS
import Lemma.Tensor.GetReshape.as.Reshape.of.GtLength_0
import Lemma.Tensor.GetMatmul.as.MatmulCastS_Get.of.Eq.Length.GtLength_0
import Lemma.Tensor.GtLength.of.GtLength
import Lemma.Tensor.SEqReshapeS.of.Eq.Eq.Dvd
open Tensor Bool List


/--
attribute generated:
- [path](?lemma=Tensor.GetTensordot.as.MatmulGet.of.GtLengthS)
- [fin](?lemma=Tensor.GetTensordot.as.MatmulGet.of.GtLengthS.fin)
- [cast](?lemma=Tensor.GetTensordot.eq.Cast_MatmulGet.of.GtLengthS)
- [cast.fin](?lemma=Tensor.GetTensordot.eq.Cast_MatmulGet.of.GtLengthS.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > s'.length)
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α (s' ++ [n, k]))
  (i : Fin s[0]) :
-- imply
  let Xi : Tensor α (s.tail ++ [m, n]) := cast (by grind) (X[i]'(GtLength.of.GtLength (by simpa) X ⟨i, by grind⟩ (j := s'.length + 2)))
  (X.tensordot Y)[i]'(GtLength.of.GtLength (by grind [List.broadcast_shape]) (X.tensordot Y) ⟨i, by grind [List.broadcast_shape]⟩ (j := s'.length + 2)) ≃ Xi.matmul (Y.reshape (s.tail.take (s.tail.length - s'.length) ++ s' ++ [n, k]) (by simp)) (by grind) := by
-- proof
  simp only [GetElem.getElem]
  have := Tensordot.as.Matmul.of.GtLengthS h X Y
  have := Eq_Cast.of.SEq this
  rw [this]
  rw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨i, by grind [List.broadcast_shape]⟩)]
  ·
    simp
    apply SEqCast.of.SEq.Eq
    ·
      simp [List.broadcast_shape]
      split_ifs
      repeat omega
      simp
      rw [Append_Append.eq.AppendAppend]
      congr
      rw [ZipWith__Append.eq.AppendZipWithS]
      apply Append.of.Eq
      simp
    ·
      have := GetMatmul.as.MatmulCastS_Get.of.Eq.Length.GtLength_0 (by grind) (by grind) (by grind) X (Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by grind)) i
      apply this.trans
      apply SEqMatmulS.of.SEq.SEq
      ·
        rfl
      ·
        apply SEqCast.of.SEq.Eq
        ·
          grind
        ·
          have h_s : s.tail.take (s.tail.length - s'.length) ++ s' ++ [n, k] = (s.take (s.length - s'.length)).tail ++ (s' ++ [n, k]) := by
            simp
            rw [← TailTake.eq.TakeTail]
            grind
          have h_broadcast := SEqReshapeS.of.Eq.Eq.Dvd (by simp) h_s (by rfl) (A := Y)
          symm
          apply h_broadcast.trans
          have h_get := GetReshape.as.Reshape.of.GtLength_0.fin (by grind) Y ⟨i, by grind⟩ (s' := s.take (s.length - s'.length))
          simp at h_get
          apply h_get.symm.trans
          apply SEqGetS.of.SEq.GtLength
          apply SEqReshapeS.of.Eq.Eq.Dvd
          ·
            simp
          ·
            rfl
  ·
    simp [List.broadcast_shape]
    split_ifs
    repeat omega
    simp
    rw [Append_Append.eq.AppendAppend]
    apply Append.of.Eq
    rw [ZipWith__Append.eq.AppendZipWithS]
    apply Append.of.Eq
    simp
  ·
    simp [List.broadcast_shape]

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > s'.length)
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α (s' ++ [n, k]))
  (i : Fin s[0]) :
-- imply
  let Xi : NDArray α (s.tail ++ [m, n]) := cast (by grind) (X[i]'(GtLength.of.GtLength.ndarray (by simpa) X ⟨i, by grind⟩ (j := s'.length + 2)))
  (X.tensordot Y)[i]'(GtLength.of.GtLength.ndarray (by grind [List.broadcast_shape]) (X.tensordot Y) ⟨i, by grind [List.broadcast_shape]⟩ (j := s'.length + 2)) ≃ Xi.matmul (Y.reshape (s.tail.take (s.tail.length - s'.length) ++ s' ++ [n, k]) (by simp)) (by grind) := by
-- proof
  simp only [GetElem.getElem]
  have h_tm := Tensordot.as.Matmul.of.GtLengthS.ndarray h X Y
  have h_get_t := GtLength.of.GtLength.ndarray (by grind [List.broadcast_shape]) (X.tensordot Y) ⟨i, by grind [List.broadcast_shape]⟩ (j := s'.length + 2)
  have h1 := SEqGetS.of.SEq.GtLength.ndarray h_get_t h_tm (i := i.val)
  simp only [GetElem.getElem] at h1
  apply h1.trans
  have := GetMatmul.as.MatmulCastS_Get.of.Eq.Length.GtLength_0.ndarray (by grind) (by grind) (by grind) X (Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by grind)) i
  apply this.trans
  apply SEqMatmulS.of.SEq.SEq.ndarray
  ·
    apply Bool.SEq.of.Eq
    rfl
  ·
    apply SEqCast.of.SEq.Eq
    ·
      grind
    ·
      have h_s : s.tail.take (s.tail.length - s'.length) ++ s' ++ [n, k] = (s.take (s.length - s'.length)).tail ++ (s' ++ [n, k]) := by
        simp
        rw [← TailTake.eq.TakeTail]
        grind
      have h_broadcast := SEqReshapeS.of.Eq.Eq.Dvd.ndarray (by simp) h_s (by rfl) (A := Y)
      symm
      apply h_broadcast.trans
      have h_get := GetReshape.as.Reshape.of.GtLength_0.ndarray (by grind) Y ⟨i, by grind⟩ (s' := s.take (s.length - s'.length))
      simp at h_get
      apply h_get.symm.trans
      apply SEqGetS.of.SEq.GtLength.ndarray
      apply SEqReshapeS.of.Eq.Eq.Dvd.ndarray
      ·
        simp
      ·
        rfl

#ndarray_fin_providers ndarray


-- created on 2026-01-11
-- updated on 2026-12-26
