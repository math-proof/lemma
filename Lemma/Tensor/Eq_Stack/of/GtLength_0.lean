import Lemma.Tensor.Eq_Stack
open Tensor


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s) :
-- imply
  X ≃ [i < X.length] X[i] := by
-- proof
  cases s with
  | nil =>
    exact absurd h (Nat.lt_irrefl 0)
  | cons s₀ s =>
    conv in X =>
      rw [Eq_Stack X]
    constructor <;>
      congr

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s) :
-- imply
  X ≃ [i : X.length] X[i] := by
-- proof
  cases s with
  | nil =>
    exact absurd h (Nat.lt_irrefl 0)
  | cons s₀ s =>
    conv in X =>
      rw [Eq_Stack.ndarray X]
    constructor <;>
      congr


-- created on 2025-07-02
-- updated on 2026-12-20
