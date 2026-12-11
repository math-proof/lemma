import Def.Data.Tensor.Softmax
open Exp


@[path]
private lemma main
  [Exp α]
-- given
  (X : Tensor α s)
  (d : ℕ) :
-- imply
  X.softmax d = exp X / ((exp X).sum d).keepdim := by
-- proof
  unfold Tensor.softmax
  simp

@[path]
private lemma ndarray
  [Exp α]
-- given
  (X : NDArray α s)
  (d : ℕ) :
-- imply
  X.softmax d = exp X / ((exp X).sum d).keepdim := by
-- proof
  unfold NDArray.softmax
  simp


-- created on 2020-12-28
-- updated on 2026-12-11
