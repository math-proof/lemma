import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Def.Tensor_Append.Tensor_AppendBroadcastShape.Tensor_Append
open Bool List


/--
attribute generated:
- [path](?lemma=Tensor.Tensordot.as.Matmul.of.GtLengthS)
- [cast](?lemma=Tensor.Tensordot.eq.Cast_Matmul.of.GtLengthS)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > s'.length)
  (X : Tensor α (s ++ [m, n]))
  (Y : Tensor α (s' ++ [n, k])) :
-- imply
  X.tensordot Y ≃ X.matmul (Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by simp)) (by grind) := by
-- proof
  unfold Tensor.tensordot
  simp [h]
  split_ifs with h'
  ·
    omega
  ·
    apply SEqCast.of.SEq.Eq
    ·
      simp [List.broadcast_shape]
      split_ifs with h₀ h₁
      ·
        omega
      ·
        omega
      ·
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith__Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ·
      rfl

@[path, cast]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
  {s s' : List ℕ}
-- given
  (h : s.length > s'.length)
  (X : NDArray α (s ++ [m, n]))
  (Y : NDArray α (s' ++ [n, k])) :
-- imply
  SEq (Vector := fun shape => NDArray α shape)
    (X.tensordot Y)
    (X.matmul (Y.reshape (s.take (s.length - s'.length) ++ s' ++ [n, k]) (by simp)) (by grind)) := by
-- proof
  unfold NDArray.tensordot
  simp [h]
  split_ifs with h'
  ·
    omega
  ·
    apply SEqCast.of.SEq.Eq
    ·
      simp [List.broadcast_shape]
      split_ifs with h₀ h₁
      ·
        omega
      ·
        omega
      ·
        simp
        rw [Append_Append.eq.AppendAppend]
        apply Append.of.Eq
        rw [ZipWith__Append.eq.AppendZipWithS]
        apply Append.of.Eq
        simp
    ·
      rfl


-- created on 2026-01-11
-- updated on 2026-12-11
