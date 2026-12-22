import Lemma.Tensor.SelectRepeat.as.Select_Mod_Get.of.Lt_MulGet.GtLength
open Tensor Nat


@[path]
private lemma main
  {d : Fin s.length}
-- given
  (h_i : i < n * s[d])
  (X : Tensor α s) :
-- imply
  (X.repeat d n).select ⟨d, by simp⟩ ⟨i, by simp_all⟩ ≃ X.select d ⟨i % s[d], LtMod.of.Lt_Mul h_i⟩ := by
-- proof
  apply SelectRepeat.as.Select_Mod_Get.of.Lt_MulGet.GtLength _ h_i

@[path]
private lemma ndarray
  {d : Fin s.length}
-- given
  (h_i : i < n * s[d])
  (X : NDArray α s) :
-- imply
  (X.repeat d n).select ⟨d, by simp⟩ ⟨i, by simp_all⟩ ≃ X.select d ⟨i % s[d], LtMod.of.Lt_Mul h_i⟩ := by
-- proof
  apply SelectRepeat.as.Select_Mod_Get.of.Lt_MulGet.GtLength.ndarray _ h_i


-- created on 2025-10-05
-- updated on 2026-12-22
