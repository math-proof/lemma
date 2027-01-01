import Lemma.List.EqLengthTake.GeLength
import Lemma.List.EqLengthReplicate
import Lemma.List.ZipWithHMul.eq.Replicate_0.of.Eq_Length
import Lemma.List.ZipWith.eq.ZipWith__Take.of.Le
open List


@[path]
private lemma main
  [MulZeroClass α]
  {s : List α}
-- given
  (h : s.length ≥ l) :
-- imply
  List.zipWith HMul.hMul (List.replicate l 0) s = List.replicate l 0 := by
-- proof
  have h_Eq := EqLengthReplicate (0 : α) l
  rw [← h_Eq] at h
  have h₁ := ZipWith.eq.ZipWith__Take.of.Le (f := HMul.hMul) h
  rw [h_Eq] at h₁
  have h_Eq' := EqLengthTake.GeLength h
  rw [h_Eq] at h_Eq'
  have h₂ := ZipWithHMul.eq.Replicate_0.of.Eq_Length h_Eq'.symm
  rwa [h₂] at h₁


-- created on 2025-05-02
