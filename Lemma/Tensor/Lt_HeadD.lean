import Lemma.Tensor.Length.eq.Get_0.of.GtLength_0
import Lemma.List.HeadD.eq.Get_0.of.GtLength_0
import Lemma.Tensor.GtLength_0
open Tensor List


@[path]
private lemma main
  {X : Tensor α s}
-- given
  (i : Fin X.length)
  (d : ℕ := 1) :
-- imply
  i < s.headD d := by
-- proof
  have h_length := GtLength_0 i
  rw [HeadD.eq.Get_0.of.GtLength_0 h_length]
  rw [Get_0.eq.Length.of.GtLength_0 h_length X]
  simp

@[path]
private lemma ndarray
  {X : NDArray α s}
-- given
  (i : Fin X.length)
  (d : ℕ := 1) :
-- imply
  i < s.headD d := by
-- proof
  have h_length := GtLength_0.ndarray i
  rw [HeadD.eq.Get_0.of.GtLength_0 h_length]
  rw [Get_0.eq.Length.of.GtLength_0.ndarray h_length X]
  simp


-- created on 2025-10-06
-- updated on 2026-12-13
