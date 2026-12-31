import Lemma.Int.EqSign_1.Gt_0
import Lemma.Bool.Ne.is.NotEq
import Lemma.Int.Sign.eq.Neg1.Lt_0
import Lemma.Int.AddSub.eq.Sub_Sub
import Lemma.Nat.Le_Sub_1.of.Lt
import Lemma.Nat.LeAdd_1.of.Lt
import Lemma.Set.In_Icc.of.Ge0MulSubS.Le
import Lemma.Set.EqFMod.of.Gt_Zero.Icc0Sub_1
import Lemma.Set.EqFMod.of.Lt_0.IccAdd_1'0
open Set Bool Nat Int


@[path]
private lemma main
  {n d : ℤ}
-- given
  (h : 0 ≥ n * (n - d + sign d)) :
-- imply
  n.fmod d = n := by
-- proof
  -- Consider the cases for the sign of d
  if h_d : d = 0 then
    rw [h_d]
    norm_num
  else if h_d' : d > 0 then
    have := EqSign_1.Gt_0 h_d'
    rw [this] at h
    rw [AddSub.eq.Sub_Sub] at h
    have := GeSub_1.of.Gt h_d'
    have h_Mem : n ∈ Icc 0 (d - 1) := by
      apply In_Icc.of.Ge0MulSubS.Le _ this
      norm_num
      exact h
    apply EqFMod.of.Gt_Zero.Icc0Sub_1 h_d' h_Mem
  else
    have := Le.of.NotGt h_d'
    have h_d := Ne.of.NotEq h_d
    have h_d := Lt.of.Le.Ne this h_d
    have := Sign.eq.Neg1.Lt_0 h_d
    rw [this] at h
    rw [Add_Neg.eq.Sub] at h
    rw [SubSub.eq.Sub_Add] at h
    have := LeAdd_1.of.Lt h_d
    rw [mul_comm] at h
    have h_Mem : n ∈ Icc (d + 1) 0 := by
      apply In_Icc.of.Ge0MulSubS.Le _ this
      norm_num
      exact h
    apply EqFMod.of.Lt_0.IccAdd_1'0 h_d h_Mem


-- created on 2025-03-29
-- updated on 2026-12-31
