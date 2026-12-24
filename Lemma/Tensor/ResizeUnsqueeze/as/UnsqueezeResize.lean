import Lemma.List.SetInsertIdx.eq.InsertIdxSet.of.GtLength
import Lemma.Tensor.EqGetUnsqueeze_0
import Lemma.Tensor.GetResize.as.ResizeGet.of.GtGet_0.GtVal_0
import Lemma.Tensor.GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0
import Lemma.Tensor.SEq.of.All_SEqGetS.Eq.GtLength_0
open Bool List Tensor


/--
attribute generated:
- [path](?lemma=Tensor.ResizeUnsqueeze.as.UnsqueezeResize)
- [comm](?lemma=Tensor.UnsqueezeResize.as.ResizeUnsqueeze)
- [cast](?lemma=Tensor.ResizeUnsqueeze.eq.Cast_UnsqueezeResize)
-/
@[path, comm, cast]
private lemma main
  [Zero α]
-- given
  (X : Tensor α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.unsqueeze d).resize ⟨d + 1, by rw [LengthInsertIdx.eq.Add_Length_1.of.GeLength (by grind)]; grind⟩ n ≃ (X.resize d n).unsqueeze d := by
-- proof
  induction s generalizing n with
  | nil =>
    exact d.elim0
  | cons s₀ s ih =>
    apply SEq.of.All_SEqGetS.Eq.GtLength_0 (by grind)
      (SetInsertIdx.eq.InsertIdxSet.of.GtLength (i := d) (n := n) (s := s₀ :: s) (by grind) 1)
    intro t
    have h_t := t.isLt
    rw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (by grind) (by grind)]
    apply SEqCast.of.SEq.Eq (by simp)
    simp
    match h_d : d with
    | ⟨0, h_lt⟩ =>
      simp
      repeat erw [EqGetUnsqueeze_0.nat.fin]
      rfl
    | ⟨d + 1, h_d⟩ =>
      rw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by grind) (by grind) (by grind)]
      simp
      conv_rhs => erw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by grind) (by grind) (by grind)]
      simp
      apply SEq_Cast.of.SEq.Eq (by simp)
      erw [GetResize.eq.Cast_ResizeGet.of.GtGet_0.GtVal_0.fin (by grind) (by grind)]
      apply ih (X.get t) ⟨d, by grind⟩ n

@[path, comm, cast]
private lemma ndarray
  [Zero α]
-- given
  (X : NDArray α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.unsqueeze d).resize ⟨d + 1, by rw [LengthInsertIdx.eq.Add_Length_1.of.GeLength (by grind)]; grind⟩ n ≃ (X.resize d n).unsqueeze d := by
-- proof
  induction s generalizing n with
  | nil =>
    exact d.elim0
  | cons s₀ s ih =>
    apply SEq.of.All_SEqGetS.Eq.GtLength_0.ndarray (by grind)
      (SetInsertIdx.eq.InsertIdxSet.of.GtLength (i := d) (n := n) (s := s₀ :: s) (by grind) 1)
    intro t
    have h_t := t.isLt
    apply SEq.trans (GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray
      (d := ⟨d + 1, by rw [LengthInsertIdx.eq.Add_Length_1.of.GeLength (by grind)]; grind⟩)
      (i := t.val) (X := X.unsqueeze d) (n := n) (by grind) (by grind))
    simp
    match h_d : d with
    | ⟨0, h_lt⟩ =>
      simp
      apply SEq.symm
      apply Bool.SEq.of.Eq
      have h0 : (X.unsqueeze 0)[t] = X := by
        simpa only [GetElem.getElem, Fin.val_mk] using
          EqGetUnsqueeze_0.ndarray_nat (X := X)
            ⟨t.val, by change t.val < 1; grind⟩
      have hW : ((X.resize 0 n).unsqueeze 0).get
        ⟨t.val, by change t.val < 1; grind⟩ = X.resize 0 n := by
        simpa only [GetElem.getElem, Fin.val_mk] using
          EqGetUnsqueeze_0.ndarray_nat (X := X.resize 0 n)
            ⟨t.val, by change t.val < 1; grind⟩
      refine hW.trans ?_
      symm
      exact congrArg (fun Y : NDArray α (s₀ :: s) => Y.resize 0 n) h0
    | ⟨d + 1, h_lt⟩ =>
      rw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray (by grind) (by grind) (by grind)]
      have hR := GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray
        (d := d + 1) (i := t.val)
        (s := (s₀ :: s).set (d + 1) n)
        (X := X.resize ⟨d + 1, h_lt⟩ n)
        (by grind) (by grind) h_t
      refine SEq.trans ?_ (Bool.SEq.of.Eq hR.symm)
      simp
      apply SEq_Cast.of.SEq.Eq (by simp)
      change (((X.get t).unsqueeze d).resize
        ⟨d + 1, by rw [LengthInsertIdx.eq.Add_Length_1.of.GeLength (by grind)]; grind⟩ n) ≃
        (X.resize ⟨d + 1, h_lt⟩ n)[t].unsqueeze d
      apply SEq.trans (ih (X.get t) ⟨d, by grind⟩ n)
      apply SEq.symm
      exact SEq.of.Eq (congrArg (fun Z => Z.unsqueeze d)
        ((SEq.is.Eq _ _).mp (GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray
          (d := ⟨d + 1, h_lt⟩) (i := t.val) (X := X) (n := n) (by grind) (by grind))))


-- created on 2026-07-12
-- updated on 2026-12-24
