import Lemma.Bool.SEq.is.EqCast.of.Eq
import Def.Tensor.Tensor.DvdProdS.ListNat
import Instance.LinearAlgebra.Matrix.Matmul
import Def.Tensor_Append.Tensor_Append.Tensor_Append
open Bool List Fin
set_option maxHeartbeats 200000


/--
attribute generated:
- [path](?lemma=Tensor.Einsum.as.SelectBmm.of.GeLength_2)
- [cast](?lemma=Tensor.Einsum.as.SelectBmm.of.GeLength_2)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (X : Tensor α s)
  (Y : Tensor α [n']) :
-- imply
  let batch_size := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let X' : Tensor α (batch_size ++ [k, n]) := cast (by rw [EqAppendTake__ListGet.of.GeLength_2 h_s]) X
  let X' : Tensor α (batch_size ++ [k, n ⊔ n']) := cast (by simp) (X'.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
  let Y' : Tensor α [n ⊔ n'] := Y.resize ⟨0, by grind⟩ (n ⊔ n')
  let Y' := Y'.reshape (batch_size ++ [n ⊔ n', 1]) (by simp)
  X.einsum Y ≃ (X'.bmm Y').select ⟨s.length - 1, by simp [batch_size]; omega⟩ ⟨0, by grind⟩ := by
-- proof
  unfold Tensor.einsum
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
    ·
      simp at h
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
  (X : NDArray α s)
  (Y : NDArray α [n']) :
-- imply
  let batch_size := s.take (s.length - 2)
  let k := s[s.length - 2]
  let n := s[s.length - 1]
  let X' : NDArray α (batch_size ++ [k, n]) := cast (by rw [EqAppendTake__ListGet.of.GeLength_2 h_s]) X
  let X' : NDArray α (batch_size ++ [k, n ⊔ n']) := cast (by simp) (X'.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
  let Y' : NDArray α [n ⊔ n'] := Y.resize ⟨0, by grind⟩ (n ⊔ n')
  let Y' := Y'.reshape (batch_size ++ [n ⊔ n', 1]) (by simp)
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
    ·
      simp at h
  ·
    simp [List.matmul_shape]
    simp [show s ≠ [] by grind]
    simp [show s.length ≠ 1 by grind]
    rw [EraseIdxAppend.eq.Append_EraseIdx.of.LeLength (by grind)]
    simp [EraseIdx.eq.Append_Drop_Add_1]
    simp [show s.length - 1 - (s.length - 2) = 1 by omega]
    simp [show s.length - 2 + 1 = s.length - 1 by omega]
    rw [DropLast.eq.Take_SubLength_1]


-- created on 2026-08-14
-- updated on 2026-12-25
