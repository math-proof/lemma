import Lemma.Tensor.SumStack.as.SumStack_Cast.of.Eq
open Bool Tensor


@[path]
private lemma main
  [AddMonoid α]
-- given
  (h : s = s')
  (X : Fin n → Tensor α s) :
-- imply
  let h := congrArg (Tensor α) h
  cast h (∑ i < n, X[i]) = ∑ i < n, cast h X[i] := by
-- proof
  apply EqCast.of.SEq
  apply SumStack.as.SumStack_Cast.of.Eq h

@[path]
private lemma ndarray
  [AddMonoid α]
-- given
  (h : s = s')
  (X : Fin n → NDArray α s) :
-- imply
  let h := congrArg (NDArray α) h
  cast h (([i : n] X[i]).sum 0) = ([i : n] cast h X[i]).sum 0 := by
-- proof
  subst h
  rfl


-- created on 2026-07-22
-- updated on 2026-12-25
