import Lemma.Nat.Le.ou.Gt
import Lemma.Nat.EqMul1
import Lemma.Nat.LtMulS.of.Le.Lt.Gt_0.Gt_0
import Lemma.Tensor.Get.of.Eq.GtLength_0
import Lemma.Tensor.SEqResize_0.of.Eq_Get_0.GtLength_0
open Bool List Nat Tensor
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.GetResize_0.as.Get.of.GtLength_0)
- [fin](?lemma=Tensor.GetResize_0.as.Get.of.GtLength_0.fin)
- [cast](?lemma=Tensor.GetResize_0.eq.Cast_Get.of.GtLength_0)
- [cast.fin](?lemma=Tensor.GetResize_0.eq.Cast_Get.of.GtLength_0.fin)
-/
@[path, fin, cast, cast.fin]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : Tensor α s)
  (i : Fin s[0])
  (n : ℕ) :
-- imply
  (X.resize ⟨0, by grind⟩ (s[0] ⊔ n))[i]'(by rw [Length.eq.Get_0.of.GtLength_0 (by grind)]; grind) ≃ X[i]'(GtLength.of.GtLength_0 h X i) := by
-- proof
  obtain h_le | h_lt := Le.ou.Gt s[0] n
  ·
    have h_size : s[0] ⊔ n = n := by grind
    have := Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0 h X (s[0] ⊔ n)
    have := Get.of.Eq.GtLength_0 (by grind) this ⟨i, by grind⟩
    simp at this
    have := SEq.of.Eq this
    apply this.trans
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (i := ⟨i, by grind⟩) (by grind)]
    apply SEqCast.of.SEq.Eq (by simp [TailSet_0.eq.Tail])
    simp
    have h_div : n / s[0] > 0 := by simp; grind
    have h_lt : i < n / s[0] * s[0] := by
      if h_i : i = ⟨0, by grind⟩ then
        subst h_i
        simp
        grind
      else
        rw [← EqMul1 i.val]
        apply LtMulS.of.Le.Lt.Gt_0.Gt_0
        ·
          simp
          grind
        ·
          simp
          grind
        ·
          grind
        ·
          simp
    rw [GetAppend.eq.Get.of.Lt.fin]
    ·
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.right.fin (i := ⟨i, by simpa [h_size]⟩) (by grind)]
      apply SEqCast.of.SEq.Eq (by simp [TailSet_0.eq.Tail])
      ·
        simp
        erw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by grind) (by grind)]
        apply SEqCast.of.SEq.Eq (by simp [TailSet_0.eq.Tail])
        simp [EqMod.of.Lt i.isLt]
        rfl
      ·
        simp [h_size]
        rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]
    ·
      simpa [h_size]
    ·
      simp [h_size]
      rw [Set_0.eq.Cons_Tail.of.GtLength_0 (by grind)]
      simp [EqAddMulDiv]
  ·
    apply SEqGetS.of.SEq.GtLength.fin _
    apply SEqResize_0.of.Eq_Get_0.GtLength_0 h
    grind

@[path, cast]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (h : s.length > 0)
  (X : NDArray α s)
  (i : Fin s[0])
  (n : ℕ) :
-- imply
  (X.resize ⟨0, by grind⟩ (s[0] ⊔ n))[i]'(by rw [Length.eq.Get_0.of.GtLength_0.ndarray (by grind)]; grind) ≃ X[i]'(GtLength.of.GtLength_0.ndarray h X i) := by
-- proof
  obtain h_le | h_lt := Le.ou.Gt s[0] n
  ·
    have h_size : s[0] ⊔ n = n := by grind
    have := Resize_0.eq.Cast_AppendCast_Repeat_0.of.GtLength_0.ndarray h X (s[0] ⊔ n)
    have := Get.of.Eq.GtLength_0.ndarray (by grind) this ⟨i, by grind⟩
    simp at this
    have := SEq.of.Eq this
    apply this.trans
    apply SEq.trans (GetCast.as.Get.of.Eq.GtLength_0.ndarray_right (i := ⟨i, by grind⟩) (by grind) _ _)
    have h_div : n / s[0] > 0 := by simp; grind
    have h_lt : i < n / s[0] * s[0] := by
      if h_i : i = ⟨0, by grind⟩ then
        subst h_i
        simp
        grind
      else
        rw [← EqMul1 i.val]
        apply LtMulS.of.Le.Lt.Gt_0.Gt_0
        ·
          simp
          grind
        ·
          simp
          grind
        ·
          grind
        ·
          simp
    have h_append := GetAppend.eq.Get.of.Lt.ndarray
      (i := i.val)
      (n := (s[0] ⊔ n) / s[0] * s[0])
      (m := (s[0] ⊔ n) % s[0])
      (s := s.tail)
      (h := by rwa [h_size])
      (A := cast (congrArg (NDArray α) (by simp [Set_0.eq.Cons_Tail.of.GtLength_0 h])) (X.repeat ⟨0, h⟩ ((s[0] ⊔ n) / s[0])))
      (B := 0)
    simp only [GetElem.getElem] at h_append
    simp only [GetElem.getElem]
    rw [h_append]
    ·
      apply SEq.trans (GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
        (s' := (s[0] ⊔ n) / s[0] * s[0] :: s.tail)
        (s := s.set 0 ((s[0] ⊔ n) / s[0] * s[0]))
        (i := ⟨i, by simpa [h_size] using h_lt⟩)
        (h₀ := by simp)
        (h₁ := Set_0.eq.Cons_Tail.of.GtLength_0 h ((s[0] ⊔ n) / s[0] * s[0]))
        (X := X.repeat ⟨0, h⟩ ((s[0] ⊔ n) / s[0])))
      simp
      erw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray (by grind) (by grind)]
      apply SEqCast.of.SEq.Eq (by simp [TailSet_0.eq.Tail])
      simp [EqMod.of.Lt i.isLt]
      rfl
    ·
      rw [Set_0.eq.Cons_Tail.of.GtLength_0 h]
      simp [EqAddMulDiv]
  ·
    apply SEqGetS.of.SEq.GtLength.ndarray _
    apply SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray h
    grind


-- created on 2026-07-09
-- updated on 2026-12-24
