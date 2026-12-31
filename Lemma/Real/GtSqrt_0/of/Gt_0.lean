import Lemma.Real.GeSqrt_0
import Lemma.Real.NeSqrt_0.of.Gt_0
import Lemma.Nat.Gt.is.Ge.Ne
open Real Nat


@[path]
private lemma main
  {x : ℝ}
-- given
  (h : x > 0) :
-- imply
  √x > 0 := by
-- proof
  have := GeSqrt_0 x
  have h_Ne := NeSqrt_0.of.Gt_0 h
  exact Gt.of.Ge.et.Ne this h_Ne


-- created on 2018-07-17
-- updated on 2027-01-01
