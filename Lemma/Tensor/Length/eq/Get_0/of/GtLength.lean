module
public import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
open Tensor


@[path]
private lemma main
-- given
  (h : s.length > n)
  (X : Tensor α s) :
-- imply
  X.length = s[0]'(Nat.zero_lt_of_lt h) :=
-- proof
  Length.eq.Get_0.of.GtLength_0 (Nat.zero_lt_of_lt h) X

@[path]
private lemma ndarray
-- given
  (h : s.length > n)
  (X : NDArray α s) :
-- imply
  X.length = s[0]'(Nat.zero_lt_of_lt h) :=
-- proof
  Length.eq.Get_0.of.GtLength_0.ndarray (Nat.zero_lt_of_lt h) X


-- created on 2025-06-25
-- updated on 2026-12-29
