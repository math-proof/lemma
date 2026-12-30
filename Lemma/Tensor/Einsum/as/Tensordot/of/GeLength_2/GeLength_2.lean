import Lemma.Bool.SEq.is.EqCast.of.Eq
import Def.Tensor.Tensor_MatmulShape.Tensor
open Bool List Tensor Fin
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.Einsum.as.Tensordot.of.GeLength_2.GeLength_2)
- [cast](?lemma=Tensor.Einsum.eq.Cast_Tensordot.of.GeLength_2.GeLength_2)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (h_s' : s'.length ≥ 2)
  (X : Tensor α s)
  (Y : Tensor α s') :
-- imply
  let batch_size := s.take (s.length - 2)
  let batch_size' := s'.take (s'.length - 2)
  let m := s[s.length - 2]
  let n := s[s.length - 1]
  let n' := s'[s'.length - 2]
  let k := s'[s'.length - 1]
  let X' : Tensor α (batch_size ++ [m, n]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) X
  let Y' : Tensor α (batch_size' ++ [n', k]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) Y
  let X' : Tensor α (batch_size ++ [m, n ⊔ n']) := cast (by simp) (X'.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
  let Y' : Tensor α (batch_size' ++ [n ⊔ n', k]) := cast (by simp) (Y'.resize ⟨batch_size'.length, by grind⟩ (n ⊔ n'))
  X.einsum Y ≃ (Tensor.tensordot X' Y') := by
-- proof
  unfold einsum
  apply SEq.of.Eq_Cast.Eq
  ·
    have hs0 : s.length ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) h_s)
    have hs'0 : s'.length ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) h_s')
    simp only [hs0, hs'0]
    split_ifs <;> grind
  ·
    unfold List.matmul_shape
    split_ifs <;> grind

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (h_s : s.length ≥ 2)
  (h_s' : s'.length ≥ 2)
  (X : NDArray α s)
  (Y : NDArray α s') :
-- imply
  let batch_size := s.take (s.length - 2)
  let batch_size' := s'.take (s'.length - 2)
  let m := s[s.length - 2]
  let n := s[s.length - 1]
  let n' := s'[s'.length - 2]
  let k := s'[s'.length - 1]
  let X' : NDArray α (batch_size ++ [m, n]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) X
  let Y' : NDArray α (batch_size' ++ [n', k]) := cast (by rwa [EqAppendTake__ListGet.of.GeLength_2]) Y
  let X' : NDArray α (batch_size ++ [m, n ⊔ n']) := cast (by simp) (X'.resize ⟨batch_size.length + 1, by grind⟩ (n ⊔ n'))
  let Y' : NDArray α (batch_size' ++ [n ⊔ n', k]) := cast (by simp) (Y'.resize ⟨batch_size'.length, by grind⟩ (n ⊔ n'))
  X.einsum Y ≃ (NDArray.tensordot X' Y') := by
-- proof
  unfold NDArray.einsum
  apply SEq.of.Eq_Cast.Eq
  ·
    have hs0 : s.length ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) h_s)
    have hs'0 : s'.length ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide) h_s')
    simp only [hs0, hs'0]
    split_ifs <;> grind
  ·
    unfold List.matmul_shape
    split_ifs <;> grind


-- created on 2026-07-20
-- updated on 2026-12-14
