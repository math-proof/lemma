import Def.Tensor_Append.Tensor_AppendBroadcastShape.EqLengthS.Tensor_Append
import Lemma.Tensor.EqBmm_0'0
import Lemma.Tensor.Resize0.eq.Zero
import Lemma.Tensor.ToVector0.eq.Zero
import Lemma.Vector.Map₂.eq.Zero.of.BFn.eq.Zero
import Lemma.Tensor.OfVector0.eq.Zero
open Tensor Vector


@[path]
private lemma main
  [NonUnitalNonAssocSemiring α]
  {s s' : List ℕ} {m t k : ℕ}
-- given
  (X : Tensor α (s ++ [m, t]))
  (h : s.length = s'.length) :
-- imply
  X.matmul (0 : Tensor α (s' ++ [t, k])) h = 0 := by
-- proof
  induction s generalizing s' with
  | nil =>
    cases s' with
    | nil =>
      unfold Tensor.matmul
      exact X.EqBmm_0'0
    | cons =>
      simp at h
  | cons n s ih =>
    cases s' with
    | nil =>
      simp at h
    | cons n' s' =>
      have h_v : List.Vector.map₂
        (fun X Y => X.matmul Y (by simp at h; omega))
        ((X.resize ⟨0, by simp⟩ (n ⊔ n')).toVector)
        (((0 : Tensor α (n' :: s' ++ [t, k])).resize ⟨0, by simp⟩ (n ⊔ n')).toVector) = 0 := by
        rw [Tensor.Resize0.eq.Zero ⟨0, by simp⟩ (n ⊔ n'), ToVector0.eq.Zero _]
        exact Map₂.eq.Zero.of.BFn.eq.Zero _
          (fun Xb : Tensor α (s ++ [m, t]) =>
            ih Xb (by simp at h; omega))
      have h_tail : s.length = s'.length := by simp at h; omega
      have hp : n ⊔ n' :: (List.broadcast_shape s s' ++ [m, k]) =
          List.broadcast_shape (n :: s) (n' :: s') ++ [m, k] := by
        simp [List.broadcast_shape]
        split_ifs
        · simp_all
        · simp_all
        · simp [List.zipWith_cons_cons]
      have h_after : cast (congrArg (Tensor α) hp)
        (Tensor.OfVector
          (0 : List.Vector (Tensor α (List.broadcast_shape s s' ++ [m, k])) (n ⊔ n'))) =
        (0 : Tensor α (List.broadcast_shape (n :: s) (n' :: s') ++ [m, k])) := by
        rw [OfVector0.eq.Zero _ (n ⊔ n')]
        exact Tensor.EqCast_0'0.of.Eq hp
      unfold Tensor.matmul
      simp (config := { zeta := true }) only []
      exact (congrArg
        (fun v => cast (congrArg (Tensor α) hp) (Tensor.OfVector v)) h_v).trans h_after

@[path]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
  {s s' : List ℕ} {m t k : ℕ}
-- given
  (X : NDArray α (s ++ [m, t]))
  (h : s.length = s'.length) :
-- imply
  X.matmul (0 : NDArray α (s' ++ [t, k])) h = 0 := by
-- proof
  induction s generalizing s' with
  | nil =>
    cases s' with
    | nil =>
      unfold NDArray.matmul
      exact EqBmm_0'0.ndarray X
    | cons =>
      simp at h
  | cons n s ih =>
    cases s' with
    | nil =>
      simp at h
    | cons n' s' =>
      have h_tail : s.length = s'.length := by simp at h; omega
      have hp : n ⊔ n' :: (List.broadcast_shape s s' ++ [m, k]) =
          List.broadcast_shape (n :: s) (n' :: s') ++ [m, k] := by
        simp [List.broadcast_shape]
        split_ifs
        · simp_all
        · simp_all
        · simp [List.zipWith_cons_cons]
      have hYr :
        ((0 : NDArray α (n' :: s' ++ [t, k])).resize ⟨0, by simp⟩ (n ⊔ n') :
          NDArray α (n ⊔ n' :: s' ++ [t, k])) = 0 :=
        Resize0.eq.Zero.ndarray ⟨0, by simp⟩ (n ⊔ n')
      have h_v : (fun i : Fin (n ⊔ n') =>
          NDArray.matmul
            ((X.resize ⟨0, by simp⟩ (n ⊔ n') : NDArray α (n ⊔ n' :: s ++ [m, t])).get
              (Fin.cast (by simp [NDArray.length]) i))
            (((0 : NDArray α (n' :: s' ++ [t, k])).resize ⟨0, by simp⟩ (n ⊔ n') :
                NDArray α (n ⊔ n' :: s' ++ [t, k])).get
              (Fin.cast (by simp [NDArray.length]) i))
            h_tail) = 0 := by
        funext i
        have hYi :
          (((0 : NDArray α (n' :: s' ++ [t, k])).resize ⟨0, by simp⟩ (n ⊔ n') :
            NDArray α (n ⊔ n' :: s' ++ [t, k])).get
            (Fin.cast (by simp [NDArray.length]) i)) = 0 := by
          rw [hYr]
          apply congrArg NDArray.mk
          funext q
          rfl
        rw [hYi]
        exact ih _ h_tail
      have h_after : cast (congrArg (NDArray α) hp)
        (NDArray.OfVector
          (0 : Fin (n ⊔ n') → NDArray α (List.broadcast_shape s s' ++ [m, k]))) =
        (0 : NDArray α (List.broadcast_shape (n :: s) (n' :: s') ++ [m, k])) := by
        rw [OfVector0.eq.Zero.ndarray _ (n ⊔ n')]
        exact EqCast_0'0.of.Eq.ndarray hp
      unfold NDArray.matmul
      simp (config := { zeta := true }) only []
      exact (congrArg
        (fun v => cast (congrArg (NDArray α) hp) (NDArray.OfVector v)) h_v).trans h_after


-- created on 2026-09-16
-- updated on 2026-12-22
