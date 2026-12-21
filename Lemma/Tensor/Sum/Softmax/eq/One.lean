import Lemma.Tensor.SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0
open Tensor


@[path]
private lemma main
  [NeZero (n : ℕ)]
-- given
  (X : Tensor ℝ [m, n]) :
-- imply
  X.softmax.sum = 1 :=
-- proof
  SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0 (by simp) (NeZero.pos n) X


-- created on 2023-03-18
-- updated on 2026-12-21
