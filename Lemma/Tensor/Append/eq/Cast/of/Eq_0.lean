import Lemma.Tensor.SEqAppend.of.Eq_0
open Tensor Bool


@[path]
private lemma cons
  {X : Tensor α (n :: s)}
  {O : Tensor α (m :: s)}
-- given
  (h : m = 0) :
-- imply
  Tensor.vstack X O = cast (by simp_all) X := by
-- proof
  apply Eq_Cast.of.SEq
  apply SEqAppend.of.Eq_0.cons h

@[path]
private lemma ndarray_cons
  {X : NDArray α (n :: s)}
  {O : NDArray α (m :: s)}
-- given
  (h : m = 0) :
-- imply
  NDArray.vstack X O = cast (by simp_all) X := by
-- proof
  apply Eq_Cast.of.SEq
  apply SEqAppend.of.Eq_0.ndarray_cons h

@[path]
private lemma main
  {X : Tensor α (bz ++ n :: s)}
  {O : Tensor α (bz ++ m :: s)}
-- given
  (h : m = 0) :
-- imply
  X ++ O = cast (by simp_all) X := by
-- proof
  apply Eq_Cast.of.SEq
  apply SEqAppend.of.Eq_0 h

@[path]
private lemma ndarray
  {X : NDArray α (bz ++ n :: s)}
  {O : NDArray α (bz ++ m :: s)}
-- given
  (h : m = 0) :
-- imply
  X ++ O = cast (by simp_all) X := by
-- proof
  apply Eq_Cast.of.SEq
  apply SEqAppend.of.Eq_0.ndarray h


-- created on 2026-01-13
-- updated on 2026-12-22
