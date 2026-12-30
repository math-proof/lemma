import Lemma.Tensor.GetAppend.eq.Get.of.Lt
import Lemma.Tensor.GetCast.as.Get.of.Eq.GtLength_0
import Lemma.Tensor.GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0
import Lemma.Tensor.Resize_0.as.AppendCast_Repeat_0.of.GtLength_0
import Lemma.Nat.EqMulDiv
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.GtLength_0
open Bool List Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SEqResize_0.of.GtLength_0)
- [cast](?lemma=Tensor.Resize_0.eq.Cast.of.GtLength_0)
-/
@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : Tensor α s) :
-- imply
  X.resize ⟨0, by grind⟩ s[0] ≃ X := by
-- proof
  rw [Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0 h_s]
  simp
  apply SEqCast.of.SEq.Eq
  ·
    simp [EqMulDiv]
    rw [EqConsGet_0Tail.GtLength_0]
  ·
    apply SEq.of.All_SEqGetS.Eq.GtLength_0 (by grind) (by simp [EqMulDiv, EqConsGet_0Tail.GtLength_0])
    intro t
    have h_t := t.isLt
    simp [EqMulDiv] at h_t
    rw [GetAppend.eq.Get.of.Lt.fin]
    ·
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (by grind) (by simp [EqMulDiv, EqConsGet_0Tail.GtLength_0]) (i := ⟨t, by simp [EqMulDiv]; grind⟩)]
      simp
      apply SEqCast.of.SEq.Eq
      ·
        simp [EqMulDiv]
      ·
        rw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by grind) (by simp [EqMulDiv]; grind)]
        apply SEqCast.of.SEq.Eq
        ·
          simp [EqMulDiv]
        ·
          simp [EqMod.of.Lt h_t]
          rfl
    ·
      simpa [EqMulDiv]

@[path, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : NDArray α s) :
-- imply
  X.resize ⟨0, by grind⟩ s[0] ≃ X := by
-- proof
  rw [Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0.ndarray h_s]
  simp
  apply SEqCast.of.SEq.Eq
  ·
    simp [EqMulDiv]
    rw [EqConsGet_0Tail.GtLength_0]
  ·
    apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (by grind) (by simp [EqMulDiv, EqConsGet_0Tail.GtLength_0])
    intro t
    have h_t := t.isLt
    simp [EqMulDiv] at h_t
    apply SEq.of.Eq
    change (NDArray.vstack _ (0 : NDArray α (s[0] % s[0] :: s.tail)))[t] = _
    erw [GetAppend.eq.Get.of.Lt.ndarray (n := s[0] / s[0] * s[0]) (m := s[0] % s[0]) (s := s.tail) (i := ↑t) (by simpa [EqMulDiv] using h_t)]
    ·
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray (by grind) (by simp [EqMulDiv, EqConsGet_0Tail.GtLength_0]) (i := ⟨t, by simp [EqMulDiv]; grind⟩)]
      simp
      apply Eq.of.SEq
      apply SEqCast.of.SEq.Eq
      ·
        simp [EqMulDiv]
      ·
        rw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray (by grind) (by simp [EqMulDiv]; grind)]
        apply SEqCast.of.SEq.Eq
        ·
          simp [EqMulDiv]
        ·
          simp [EqMod.of.Lt h_t]
          rfl


-- created on 2026-07-10
-- updated on 2026-12-24
