import Lemma.Int.GeFmod.Gt_0
import Lemma.Nat.LeMulS.of.Le.Gt_0
import Lemma.Nat.EqMul0_0
open Int Nat


@[path]
private lemma main
  {n d : ℤ}
-- given
  (h : d > 0) :
-- imply
  0 ≤ n.fmod d * d := by
-- proof
  have := GeFmod.Gt_0 (n := n) h
  have := GeMulS.of.Ge.Gt_0 this h
  rwa [EqMul0_0] at this


-- created on 2025-03-23
-- updated on 2026-12-31
