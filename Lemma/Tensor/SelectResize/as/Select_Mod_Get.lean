import Lemma.Tensor.SelectResize.as.Select_Mod_Get.of.Lt.GtLength
open Tensor


@[path]
private lemma main
  [Zero α]
  {d : Fin s.length}
  {n : ℕ}
-- given
  (i : Fin s[d])
  (X : Tensor α s) :
-- imply
  (X.resize d (s[d] ⊔ n)).select ⟨d, by simp⟩ ⟨i, by simp⟩ ≃ X.select d i := by
-- proof
  apply SelectResize.as.Select_Mod_Get.of.Lt.GtLength _ i.isLt

@[path]
private lemma ndarray
  [Zero α]
  {d : Fin s.length}
  {n : ℕ}
-- given
  (i : Fin s[d])
  (X : NDArray α s) :
-- imply
  (X.resize d (s[d] ⊔ n)).select ⟨d, by simp⟩ ⟨i, by simp⟩ ≃ X.select d i := by
-- proof
  apply SelectResize.as.Select_Mod_Get.of.Lt.GtLength.ndarray _ i.isLt


-- created on 2026-07-30
-- updated on 2026-12-25
