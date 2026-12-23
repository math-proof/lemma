import Lemma.Vector.LogSoftmax.eq.Sub_LogSumExpSub_Max
open Vector


@[path]
private lemma main
  [NeZero (n : ℕ)]
-- given
  (x : Fin n → ℝ) :
-- imply
  x.softmax.log = x - x.max - (x - x.max).exp.sum.log :=
-- proof
  LogSoftmax.eq.Sub_LogSumExpSub_Max.fun x


-- created on 2021-01-06
-- updated on 2026-12-22
