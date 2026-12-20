import Lemma.Tensor.Select_0.as.Get.of.GtGet_0.GtLength_0
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Select_0.as.Get.of.GtLength_0)
- [cast](?lemma=Tensor.Select_0.eq.Cast_Get.of.GtLength_0)
-/
@[path, cast]
private lemma main
-- given
  (h_s : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0]) :
-- imply
  X.select ⟨0, h_s⟩ i ≃ X.get ⟨i, by simp [Length.eq.Get_0.of.GtLength_0 h_s]⟩ := by
-- proof
  apply Select_0.as.Get.of.GtGet_0.GtLength_0

@[path, cast]
private lemma ndarray
-- given
  (h_s : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0]) :
-- imply
  X.select ⟨0, h_s⟩ i ≃ X.get ⟨i, by simp [Length.eq.Get_0.of.GtLength_0.ndarray h_s]⟩ := by
-- proof
  apply Select_0.as.Get.of.GtGet_0.GtLength_0.ndarray


-- created on 2025-11-07
-- updated on 2026-12-20
