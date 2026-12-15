import Lemma.List.LengthSwap.eq.Length
import Lemma.Bool.Eq.is.Eq.Eq
import Lemma.List.GetSwap.eq.Ite.of.GtLength.GtLength.GtLength
import Lemma.List.EqSwap.of.LeLength
import Lemma.List.Permute.of.Add.ge.SubLength_1
import Lemma.List.GetPermute.eq.Ite.of.GtLength.GtLength
open List Bool Nat


@[path]
private lemma main
  {s : List α}
-- given
  (i : Fin s.length)
  (d : ℕ) :
-- imply
  s.permute i (d + 1) = (s.permute i d).swap (i + d) (i + d + 1) := by
-- proof
  have h_length := LengthSwap.eq.Length (s.permute i d) (i + d) (i + d + 1)
  if h : i + d + 1 ≥ s.length then
    rw [EqSwap.of.LeLength (by simpa)]
    rw [Permute.of.Add.ge.SubLength_1]
    rw [Permute.of.Add.ge.SubLength_1.int]
    repeat grind
  else
    simp at h
    ext j t
    if h_j : j < s.length then
      simp_all
      apply Eq.is.Eq.Eq
      rw [GetSwap.eq.Ite.of.GtLength.GtLength.GtLength (by simp; linarith) (by simp_all) (by simp_all)]
      split_ifs <;>
      ·
        try simp_all
        rw [GetPermute.eq.Ite.of.GtLength.GtLength]
        simp [show s.permute i (d + 1) = s.permute i ↑(d + 1) by simp]
        rw [GetPermute.eq.Ite.of.GtLength.GtLength]
        repeat grind
    else
      simp_all


-- created on 2025-06-07
-- updated on 2026-12-14
