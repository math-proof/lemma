import Lemma.Int.FDiv.eq.SubDivSub_1.Lt_0.Gt_0
import Lemma.Int.FDiv.eq.NegDivNeg.Lt_0.Le_0
import Lemma.Nat.NotLt.is.Ge
open Int Nat


@[path]
private lemma main
  {n d : ℤ}
-- given
  (h : d < 0) :
-- imply
  n // d =
    if n > 0 then
      (n - 1) / d - 1
    else
      -(-n / d) := by
-- proof
  -- n / d here means euclidean division, ie, Int.ediv
  -- Split the proof into cases based on the sign of n
  split_ifs with h₀
  ·
    apply FDiv.eq.SubDivSub_1.Lt_0.Gt_0 h₀ h
  ·
    have := Le.of.NotGt h₀
    apply FDiv.eq.NegDivNeg.Lt_0.Le_0 this h


-- created on 2025-03-27
