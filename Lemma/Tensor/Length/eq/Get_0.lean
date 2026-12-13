import Lemma.Tensor.GtLength_0.of.GtLength_0
import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
open Nat Tensor


@[path]
private lemma main
  {X : Tensor α s}
-- given
  (i : Fin X.length) :
-- imply
  X.length = s[0]'(GtLength_0.of.GtLength_0 (Gt_0 i)) :=
-- proof
  Length.eq.Get_0.of.GtLength_0 _ X

@[path]
private lemma ndarray
  {X : NDArray α s}
-- given
  (i : Fin X.length) :
-- imply
  X.length = s[0]'(GtLength_0.of.GtLength_0.ndarray (Gt_0 i)) :=
-- proof
  Length.eq.Get_0.of.GtLength_0.ndarray _ X

@[path]
private lemma list
-- given
  (X : Tensor α s)
  (i : Fin s.length) :
-- imply
  X.length = s[0]'(Gt_0 i) :=
-- proof
  Length.eq.Get_0.of.GtLength_0 _ X

@[path]
private lemma ndarray_list
-- given
  (X : NDArray α s)
  (i : Fin s.length) :
-- imply
  X.length = s[0]'(Gt_0 i) :=
-- proof
  Length.eq.Get_0.of.GtLength_0.ndarray _ X


-- created on 2026-07-12
-- updated on 2026-12-13
