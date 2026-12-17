import Lemma.Tensor.GetToVector.eq.Get
open Tensor List


@[path]
private lemma main
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  have hi := i.isLt
  X.toVector.get ⟨i, by rwa [HeadD.eq.Get_0.of.GtLength_0 h 1]⟩ = X.get ⟨i, by rwa [Length.eq.Get_0.of.GtLength_0 h]⟩ :=
-- proof
  GetToVector.eq.Get.fin ⟨i, by simp [Length.eq.Get_0.of.GtLength_0 h X]⟩

@[path]
private lemma ndarray
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  have := i.isLt
  X.toVector ⟨i, by rwa [HeadD.eq.Get_0.of.GtLength_0 h 1]⟩ = X.get ⟨i, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray h]⟩ :=
-- proof
  GetToVector.eq.Get.ndarray ⟨i, by simpa only [Length.eq.Get_0.of.GtLength_0.ndarray h X] using i.isLt⟩

@[path]
private lemma headD
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin (s.headD 1)) :
-- imply
  X.toVector.get i = X.get ⟨i, by
    have hi := i.isLt
    simp only [HeadD.eq.Get_0.of.GtLength_0 h 1] at hi
    rwa [Length.eq.Get_0.of.GtLength_0 h]⟩ := by
-- proof
  have hi := i.isLt
  simp only [HeadD.eq.Get_0.of.GtLength_0 h 1] at hi
  apply main h X ⟨i, hi⟩

@[path]
private lemma ndarray_headD
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin (s.headD 1)) :
-- imply
  X.toVector i = X.get ⟨i, by simpa only [Length.eq.Get_0.of.GtLength_0.ndarray h, HeadD.eq.Get_0.of.GtLength_0 h 1] using i.isLt⟩ := by
-- proof
  have hi := i.isLt
  simp only [HeadD.eq.Get_0.of.GtLength_0 h 1] at hi
  apply ndarray h X ⟨i, hi⟩


-- created on 2025-10-06
-- updated on 2026-12-17
