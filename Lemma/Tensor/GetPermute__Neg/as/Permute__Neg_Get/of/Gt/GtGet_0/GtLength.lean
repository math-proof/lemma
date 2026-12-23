import Lemma.Tensor.GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetPermute__Neg.as.Permute__Neg_Get.of.Gt.GtGet_0.GtLength)
- [cast](?lemma=Tensor.GetPermute__Neg.eq.Cast_Permute__Neg_Get.of.Gt.GtGet_0.GtLength)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {i k d : ℕ}
-- given
  (h_i : i < s.length)
  (h_k : k < s[0])
  (h_d : i > d)
  (X : Tensor α s) :
-- imply
  (X.permute ⟨i, h_i⟩ (-d)).get ⟨k, by rwa [LengthPermute__Neg.eq.Get_0.of.Gt (by simp; omega)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0]⟩).permute ⟨i - 1, by simp; omega⟩ (-d) := by
-- proof
  have := GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length (i := i - 1) (d := d) (by grind) h_k (by grind) X
  grind

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {i k d : ℕ}
-- given
  (h_i : i < s.length)
  (h_k : k < s[0])
  (h_d : i > d)
  (X : NDArray α s) :
-- imply
  (X.permute ⟨i, h_i⟩ (-d)).get ⟨k, by rwa [LengthPermute__Neg.eq.Get_0.of.Gt.ndarray (by simp; omega)]⟩ ≃ (X.get ⟨k, by rwa [Length.eq.Get_0.of.GtLength_0.ndarray (by simp; omega)]⟩).permute ⟨i - 1, by simp; omega⟩ (-d) := by
-- proof
  have := GetPermute__Neg.as.Permute__Neg_Get.of.GtGet_0.LtAdd_1Length.ndarray (i := i - 1) (d := d) (by grind) h_k (by grind) X
  grind


-- created on 2026-07-04
-- updated on 2026-12-22
