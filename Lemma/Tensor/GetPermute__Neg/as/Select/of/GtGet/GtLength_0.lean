import Lemma.Tensor.GetPermuteTail.as.Select.of.GtGet.GtLength_0
import Lemma.Tensor.LengthPermute__Neg.eq.Get.of.Ge.EqVal_SubLength_1
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetPermute__Neg.as.Select.of.GtGet.GtLength_0)
- [cast](?lemma=Tensor.GetPermute__Neg.eq.Cast_Select.of.GtGet.GtLength_0)
-/
@[path, cast]
private lemma main
  {s : List ℕ}
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i = s.length - 1)
  (h_d : d ≥ i)
  (X : Tensor α s)
  (k : Fin s[i]) :
-- imply
  (X.permute i (-d)).get ⟨k, by rw [LengthPermute__Neg.eq.Get.of.Ge.EqVal_SubLength_1 h h_d]; grind⟩ ≃ X.select ⟨i, by grind⟩ ⟨k, by grind⟩ := by
-- proof
  have h_length := LengthPermute__Neg.eq.Get.of.Ge.EqVal_SubLength_1 h h_d X
  have h_bound : k < (X.permute i (-d)).length := by
    rw [h_length]
    grind
  have h_pt := Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1 h X d
  have h_tail := SEqPermuteTailS.of.LeLength (by grind) X (n := d + 1)
  have h_bound_tail : k < (X.permuteTail (d + 1)).length := by
    rw [Length.of.SEq h_tail, LengthPermuteTail.eq.Get.of.GtLength_0 (by grind)]
    grind
  apply SEq.trans (SEqGetS.of.SEq.GtLength.fin h_bound h_pt)
  apply SEq.trans (SEqGetS.of.SEq.GtLength.fin h_bound_tail h_tail)
  have := GetPermuteTail.as.Select.of.GtGet.GtLength_0 (by grind) (by grind) X (k := k)
  grind

@[path, cast]
private lemma ndarray
  {s : List ℕ}
  {i : Fin s.length}
  {d : ℕ}
-- given
  (h : i = s.length - 1)
  (h_d : d ≥ i)
  (X : NDArray α s)
  (k : Fin s[i]) :
-- imply
  (X.permute i (-d)).get ⟨k, by rw [LengthPermute__Neg.eq.Get.of.Ge.EqVal_SubLength_1.ndarray h h_d]; grind⟩ ≃ X.select ⟨i, by grind⟩ ⟨k, by grind⟩ := by
-- proof
  have h_length := LengthPermute__Neg.eq.Get.of.Ge.EqVal_SubLength_1.ndarray h h_d X
  have h_bound : k < (X.permute i (-d)).length := by
    rw [h_length]
    grind
  have h_pt := Permute__Neg.as.PermuteTail.of.Val.eq.SubLength_1.ndarray h X d
  have h_tail := SEqPermuteTailS.of.LeLength.ndarray (by grind) X (n := d + 1)
  have h_bound_tail : k < (X.permuteTail (d + 1)).length := by
    rw [Length.of.SEq.ndarray h_tail, LengthPermuteTail.eq.Get.of.GtLength_0.ndarray (by grind)]
    grind
  apply SEq.trans (EqTFnS.of.Eq.GtLength.ndarray_tensor h_bound h_pt (fun s X i => X.get i))
  apply SEq.trans (EqTFnS.of.Eq.GtLength.ndarray_tensor h_bound_tail h_tail (fun s X i => X.get i))
  have := GetPermuteTail.as.Select.of.GtGet.GtLength_0.ndarray (by grind) (by grind) X (k := k)
  grind


-- created on 2026-07-23
-- updated on 2026-12-21
