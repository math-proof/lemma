import Lemma.Tensor.Length
open Tensor


@[path]
private lemma left
  [Decidable p]
-- given
  (A B : Tensor α s) :
-- imply
  (if p then
    A
  else
    B).length = A.length := by
-- proof
  split_ifs with h
  ·
    rfl
  ·
    apply Length B A

@[path]
private lemma ndarray_left
  [Decidable p]
-- given
  (A B : NDArray α s) :
-- imply
  (if p then
    A
  else
    B).length = A.length := by
-- proof
  split_ifs with h
  ·
    rfl
  ·
    apply Length.ndarray B A

@[path]
private lemma main
  [Decidable p]
-- given
  (A B : Tensor α s) :
-- imply
  (if p then
    A
  else
    B).length = B.length := by
-- proof
  split_ifs with h
  ·
    apply Length A B
  ·
    rfl

@[path]
private lemma ndarray
  [Decidable p]
-- given
  (A B : NDArray α s) :
-- imply
  (if p then
    A
  else
    B).length = B.length := by
-- proof
  split_ifs with h
  ·
    apply Length.ndarray A B
  ·
    rfl


-- created on 2025-10-09
-- updated on 2026-12-13
