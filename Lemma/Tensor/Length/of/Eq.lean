import Lemma.Tensor.Length
open Tensor


@[path]
private lemma main
-- given
  (h : s = s')
  (A : Tensor α s)
  (B : Tensor α s') :
-- imply
  A.length = B.length := by
-- proof
  subst h
  apply Length

@[path]
private lemma ndarray
-- given
  (h : s = s')
  (A : NDArray α s)
  (B : NDArray α s') :
-- imply
  A.length = B.length := by
-- proof
  subst h
  apply Length.ndarray


-- created on 2025-10-08
-- updated on 2026-12-13
