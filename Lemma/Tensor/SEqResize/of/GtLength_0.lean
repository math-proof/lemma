import Lemma.Tensor.Resize.as.OfVectorMapToVector.of.GtVal_0
import Lemma.Tensor.SEqResizeS.of.SEq.Val.Eq
import Lemma.Tensor.SEqResize_0.of.GtLength_0
open Bool List Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.SEqResize.of.GtLength_0)
- [cast](?lemma=Tensor.Resize.eq.Cast.of.GtLength_0)
-/
@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (h_i : i < s.length)
  (X : Tensor α s) :
-- imply
  X.resize ⟨i, by grind⟩ s[i] ≃ X := by
-- proof
  induction i generalizing X s with
  | zero =>
    apply SEqResize_0.of.GtLength_0 h_i
  | succ i ih =>
    rw [Resize.eq.Cast_OfVectorMapToVector.of.GtVal_0 _ (by simp)]
    have h_s := EqCons_Tail.of.GtLength_0 (show s.length > 0 by grind)
    apply SEqCast.of.SEq.Eq
    ·
      rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
      simpa
    ·
      simp
      apply SEq.of.All_SEqGetS.Eq.GtLength_0 (by simp)
      ·
        intro t
        erw [GetOfVector.eq.Get.fin]
        erw [GetMap.eq.UFnGet.fin]
        simp
        have h_t : ↑t < X.length := by
          have h_len : X.length = s.head?.getD 1 := by
            rw [Length.eq.Get_0.of.GtLength_0 (by omega) X]
            simpa using (HeadD.eq.Get_0.of.GtLength_0 (by omega) (1 : ℕ)).symm
          have ht := t.isLt
          simp at ht
          rwa [h_len]
        erw [GetToVector.eq.Get.fin (i := ⟨t, h_t⟩)]
        have ih := ih (by grind) (X.get ⟨t, h_t⟩)
        simp at ih
        symm
        apply ih.symm.trans
        apply SEqResizeS.of.SEq.Val.Eq
        ·
          grind
        ·
          rfl
        ·
          rfl
      ·
        rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
        simpa

@[path, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (h_i : i < s.length)
  (X : NDArray α s) :
-- imply
  X.resize ⟨i, by grind⟩ s[i] ≃ X := by
-- proof
  induction i generalizing X s with
  | zero =>
    apply SEqResize_0.of.GtLength_0.ndarray h_i
  | succ i ih =>
    rw [Resize.eq.Cast_OfVectorMapToVector.of.GtVal_0.ndarray _ (by simp)]
    have h_s := EqCons_Tail.of.GtLength_0 (show s.length > 0 by grind)
    apply SEqCast.of.SEq.Eq
    ·
      rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
      simpa
    ·
      simp
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (by simp)
      ·
        intro t
        have h_of := GetOfVector.eq.Get.ndarray
          (fun r => (X.toVector r).resize ⟨i, by grind⟩ s[i + 1]) t
        simp only [GetElem.getElem] at h_of
        erw [h_of]
        simp
        have h_t : ↑t < X.length := by
          have h_len : X.length = s.head?.getD 1 := by
            rw [Length.eq.Get_0.of.GtLength_0.ndarray (by omega) X]
            simpa using (HeadD.eq.Get_0.of.GtLength_0 (by omega) (1 : ℕ)).symm
          have ht := t.isLt
          simp at ht
          rwa [h_len]
        have h_tv := GetToVector.eq.Get.ndarray (X := X) (i := ⟨t, h_t⟩)
        simp only [GetElem.getElem] at h_tv
        erw [h_tv]
        have ih := ih (by grind) (X.get ⟨t, h_t⟩)
        simp at ih
        change SEq _ _
        symm
        apply ih.symm.trans
        apply SEqResizeS.of.SEq.Val.Eq.ndarray
        ·
          grind
        ·
          rfl
        ·
          change SEq _ _
          exact ⟨rfl, HEq.rfl⟩
      ·
        rw [HeadD.eq.Get_0.of.GtLength_0 (by grind)]
        simpa


-- created on 2026-07-10
-- updated on 2026-12-24
