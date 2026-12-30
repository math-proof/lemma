import Def.Tensor_Append.Tensor_AppendBroadcastShape.Tensor_Append
import Lemma.Tensor.EqMatmul_0'0
import Lemma.Tensor.Reshape0.eq.Zero
open Tensor


@[path]
private lemma main
  [NonUnitalNonAssocSemiring α]
  {s s' : List ℕ} {m n k : ℕ}
-- given
  (X : Tensor α (s ++ [m, n])) :
-- imply
  X.tensordot (0 : Tensor α (s' ++ [n, k])) = 0 := by
-- proof
  unfold Tensor.tensordot
  split_ifs
  ·
    simp (config := { zeta := true }) only []
    have hlen : (s'.take (s'.length - s.length) ++ s).length = s'.length := by
      rw [List.length_append, List.length_take]
      omega
    rw [Tensor.EqMatmul_0'0 _ hlen]
    have hp : List.broadcast_shape (s'.take (s'.length - s.length) ++ s) s' ++ [m, k] =
        List.broadcast_shape s s' ++ [m, k] := by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      ·
        grind
      ·
        grind
      ·
        simp
        rw [List.Append_Append.eq.AppendAppend]
        apply List.Append.of.Eq
        rw [List.ZipWith_Append.eq.AppendZipWithS]
        apply List.Append.of.Eq
        simp
    rw [EqCast_0'0.of.Eq hp]
  ·
    simp (config := { zeta := true }) only []
    simp only [Reshape0.eq.Zero]
    have hlen : s.length = (s.take (s.length - s'.length) ++ s').length := by
      rw [List.length_append, List.length_take]
      omega
    rw [Tensor.EqMatmul_0'0 _ hlen]
    have hp : s.broadcast_shape (s.take (s.length - s'.length) ++ s') ++ [m, k] =
        List.broadcast_shape s s' ++ [m, k] := by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      ·
        grind
      ·
        grind
      ·
        simp
        rw [List.Append_Append.eq.AppendAppend]
        apply List.Append.of.Eq
        rw [List.ZipWith__Append.eq.AppendZipWithS]
        apply List.Append.of.Eq
        simp
    rw [EqCast_0'0.of.Eq hp]
  ·
    rw [Tensor.EqMatmul_0'0 _ (by omega)]

@[path]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
  {s s' : List ℕ} {m n k : ℕ}
-- given
  (X : NDArray α (s ++ [m, n])) :
-- imply
  X.tensordot (0 : NDArray α (s' ++ [n, k])) = 0 := by
-- proof
  unfold NDArray.tensordot
  split_ifs
  ·
    simp (config := { zeta := true }) only []
    have hlen : (s'.take (s'.length - s.length) ++ s).length = s'.length := by
      rw [List.length_append, List.length_take]
      omega
    rw [Tensor.EqMatmul_0'0.ndarray _ hlen]
    have hp : List.broadcast_shape (s'.take (s'.length - s.length) ++ s) s' ++ [m, k] =
        List.broadcast_shape s s' ++ [m, k] := by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      ·
        grind
      ·
        grind
      ·
        simp
        rw [List.Append_Append.eq.AppendAppend]
        apply List.Append.of.Eq
        rw [List.ZipWith_Append.eq.AppendZipWithS]
        apply List.Append.of.Eq
        simp
    rw [EqCast_0'0.of.Eq.ndarray hp]
  ·
    simp (config := { zeta := true }) only []
    simp only [Tensor.Reshape0.eq.Zero.ndarray]
    have hlen : s.length = (s.take (s.length - s'.length) ++ s').length := by
      rw [List.length_append, List.length_take]
      omega
    rw [Tensor.EqMatmul_0'0.ndarray _ hlen]
    have hp : s.broadcast_shape (s.take (s.length - s'.length) ++ s') ++ [m, k] =
        List.broadcast_shape s s' ++ [m, k] := by
      simp [List.broadcast_shape]
      split_ifs with h_l h_u
      ·
        grind
      ·
        grind
      ·
        simp
        rw [List.Append_Append.eq.AppendAppend]
        apply List.Append.of.Eq
        rw [List.ZipWith__Append.eq.AppendZipWithS]
        apply List.Append.of.Eq
        simp
    rw [EqCast_0'0.of.Eq.ndarray hp]
  ·
    rw [Tensor.EqMatmul_0'0.ndarray _ (by omega)]


-- created on 2026-09-16
-- updated on 2026-12-30
