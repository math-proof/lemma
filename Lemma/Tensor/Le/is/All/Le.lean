import Lemma.Tensor.All_Le.is.Le.Stack
import Lemma.Tensor.EqStack_Get
open Tensor


@[path]
private lemma main
  [LE α]
  {x y : Tensor α (n :: s)} :
-- imply
  x ≤ y ↔ ∀ i : Fin n, x[i] ≤ y[i] := by
-- proof
  constructor
  ·
    intro h
    rw [← EqStack_Get x, ← EqStack_Get y] at h
    exact All_Le.is.Le.Stack.mpr h
  ·
    intro h
    have := All_Le.is.Le.Stack.mp h
    change [i < n] x[i] ≤ [i < n] y[i] at this
    rwa [EqStack_Get, EqStack_Get] at this

@[path]
private lemma ndarray
  [LE α]
  {x y : NDArray α (n :: s)} :
-- imply
  x ≤ y ↔ ∀ i : Fin n, x[i] ≤ y[i] := by
-- proof
  constructor
  ·
    intro h
    rw [← EqStack_Get.ndarray x, ← EqStack_Get.ndarray y] at h
    exact All_Le.is.Le.Stack.ndarray.mpr h
  ·
    intro h
    have := All_Le.is.Le.Stack.ndarray.mp h
    change [i : n] x[i] ≤ [i : n] y[i] at this
    rwa [EqStack_Get.ndarray, EqStack_Get.ndarray] at this


-- created on 2022-03-31
-- updated on 2026-12-21
