import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.Ne_Nil
open Tensor List


@[path]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
-- given
  (h_s : s.length > 0)
  (h : s = s')
  (h_all : ∀ i : Fin s[0], A.get ⟨i, by simp [Length.eq.Get_0.of.GtLength_0 h_s]⟩ ≃ B.get ⟨i, by simp [Length.eq.Get_0.of.GtLength_0 (h ▸ h_s)]; aesop⟩) :
-- imply
  A ≃ B := by
-- proof
  have h_length := Length.eq.Get_0.of.GtLength_0 h_s A
  apply SEq.of.All_SEqGetS.Eq.Ne_Nil (Ne_Nil.of.GtLength_0 h_s) h
  intro i
  exact h_all ⟨i.val, by simp [← h_length]⟩

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
-- given
  (h_s : s.length > 0)
  (h : s = s')
  (h_all : ∀ i : Fin s[0], A.get ⟨i, by simp [Length.eq.Get_0.of.GtLength_0.ndarray h_s]⟩ ＝ B.get ⟨i, by simp [Length.eq.Get_0.of.GtLength_0.ndarray (h ▸ h_s)]; aesop⟩) :
-- imply
  A ＝ B := by
-- proof
  have h_length := Length.eq.Get_0.of.GtLength_0.ndarray h_s A
  apply SEq.of.All_SEqGetS.Eq.Ne_Nil.ndarray (Ne_Nil.of.GtLength_0 h_s) h
  intro i
  exact h_all ⟨i.val, by simp [← h_length]⟩


-- created on 2025-11-01
-- updated on 2026-12-20
