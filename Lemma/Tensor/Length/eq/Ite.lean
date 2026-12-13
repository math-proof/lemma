import Lemma.Tensor.EqLength_0.of.Eq_Nil
open Tensor


@[path]
private lemma main
  {X : Tensor α s} :
-- imply
  X.length = if h : s.length > 0 then
    s[0]
  else
    0 := by
-- proof
  split_ifs with h
  ·
    apply Length.eq.Get_0.of.GtLength_0 h
  ·
    simp at h
    apply EqLength_0.of.Eq_Nil h

@[path]
private lemma ndarray
  {X : NDArray α s} :
-- imply
  X.length = if h : s.length > 0 then
    s[0]
  else
    0 := by
-- proof
  split_ifs with h
  ·
    apply Length.eq.Get_0.of.GtLength_0.ndarray h
  ·
    simp at h
    apply EqLength_0.of.Eq_Nil.ndarray h


-- created on 2025-06-24
-- updated on 2026-12-13
