import Lemma.List.SetInsertIdx_Succ.eq.InsertIdxSet.of.GtLength
import Lemma.Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.ResizeUnsqueeze.as.UnsqueezeResize_0.of.Gt_0
open Bool List Nat Tensor
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.ResizeUnsqueeze_Succ.as.UnsqueezeResize)
- [comm](?lemma=Tensor.UnsqueezeResize.as.ResizeUnsqueeze_Succ)
- [cast](?lemma=Tensor.ResizeUnsqueeze_Succ.eq.Cast_UnsqueezeResize)
-/
@[path, comm, cast]
private lemma main
  [Zero α]
-- given
  (X : Tensor α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.unsqueeze d.succ).resize ⟨d, by rw [LengthInsertIdx.eq.Add_Length_1.of.GeLength (by grind)]; grind⟩ n ≃ (X.resize d n).unsqueeze d.succ := by
-- proof
  induction s generalizing n with
  | nil =>
    exact d.elim0
  | cons s₀ s ih =>
    match h_d : d with
    | ⟨0, h_lt⟩ =>
      simp
      apply ResizeUnsqueeze.as.UnsqueezeResize_0.of.Gt_0
      simp
      rw [EqMod.of.Lt (by omega)]
      omega
    | ⟨d + 1, h_d⟩ =>
      apply SEq.of.All_SEqGetS.Eq.GtLength_0 (by grind)
        (SetInsertIdx_Succ.eq.InsertIdxSet.of.GtLength (i := d.succ) (n := n) (s := s₀ :: s) (by grind) 1)
      intro t
      have h_t := t.isLt
      erw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.GtLength_0.fin (by grind) (by grind)]
      apply SEq_Cast.of.SEq.Eq (by simp)
      simp
      erw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (d := ⟨d + 1, by grind⟩) (by grind) (by grind)]
      conv_rhs => erw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (d := ⟨d + 1, by grind⟩) (by grind) (by grind)]
      simp
      apply SEqCast.of.SEq.Eq (by simp)
      erw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by grind) (by grind) (by grind)]
      simp
      apply ih (X.get t) ⟨d, by grind⟩ n

@[path, comm, cast]
private lemma ndarray
  [Zero α]
-- given
  (X : NDArray α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.unsqueeze d.succ).resize ⟨d, by rw [LengthInsertIdx.eq.Add_Length_1.of.GeLength (by grind)]; grind⟩ n ≃ (X.resize d n).unsqueeze d.succ := by
-- proof
  induction s generalizing n with
  | nil =>
    exact d.elim0
  | cons s₀ s ih =>
    match h_d : d with
    | ⟨0, h_lt⟩ =>
      simp
      apply ResizeUnsqueeze.as.UnsqueezeResize_0.of.Gt_0.ndarray
      simp
      rw [EqMod.of.Lt (by omega)]
      omega
    | ⟨d + 1, h_d⟩ =>
      apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (by grind)
        (SetInsertIdx_Succ.eq.InsertIdxSet.of.GtLength (i := d.succ) (n := n) (s := s₀ :: s) (by grind) 1)
      intro t
      have h_t := t.isLt
      apply SEq.trans (GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray
        (d := ⟨d + 1, by grind⟩) (i := t.val) (X := X.unsqueeze (d + 2)) (n := n)
        (by grind) (by grind))
      have hR := GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0.ndarray
        (i := t.val) (s := (s₀ :: s).set (d + 1) n)
        (X := X.resize ⟨d + 1, by grind⟩ n) (by grind) (by grind) (d + 1)
      refine SEq.trans ?_ (SEq.symm hR)
      have hU := GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.GtLength_0.ndarray
        (i := t.val) (s := s₀ :: s) (X := X) (by grind) (by grind) (d + 1)
      have hG := GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray
        (d := ⟨d + 1, by grind⟩) (i := t.val) (X := X) (n := n) (by grind) (by grind)
      have hUeq : (X.unsqueeze (d + 2))[t] = X[t].unsqueeze (d + 1) := (SEq.is.Eq _ _).mp hU
      have hGeq : (X.resize ⟨d + 1, by grind⟩ n)[t] = X[t].resize ⟨d, by grind⟩ n := (SEq.is.Eq _ _).mp hG
      change (X.unsqueeze (d + 2))[t].resize ⟨d, by grind⟩ n ≃
        (X.resize ⟨d + 1, by grind⟩ n)[t].unsqueeze (d + 1)
      rw [hUeq, hGeq]
      apply ih (X.get t) ⟨d, by grind⟩ n


-- created on 2026-07-13
-- updated on 2026-12-25
