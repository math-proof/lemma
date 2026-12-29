import Lemma.List.Ne_Nil.is.GeLength_1
import Lemma.Tensor.Dot.eq.GetSumMul
import Lemma.Tensor.Dot.eq.SelectSumMul
import Lemma.Tensor.Dot.eq.SumMul
import Lemma.Tensor.Dot.eq.SumMulResizeS_0
import Lemma.Tensor.GetSelect_1.as.Get.of.Lt.GtGet_0.GtLength_0
import Lemma.Tensor.GetSum_2.eq.SumGet__1
import Lemma.Tensor.SEqRepeatS.of.SEq
open Bool List Tensor Vector
set_option maxHeartbeats 500000
attribute [local irreducible] List.prod


/--
attribute generated:
- [path](?lemma=Tensor.GetDot.eq.DotGet)
- [fin](?lemma=Tensor.GetDot.eq.DotGet.fin)
-/
@[path, fin]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α [n, k])
  (Y : Tensor α [n', k'])
  (i : Fin n) :
-- imply
  (X ⬝ᵥ Y)[i]'(GtLengthDot.of.LeLengthS.Ne_Nil (by simp) (by apply GeLength_1.of.Ne_Nil (by simp)) X Y i) = X[i] ⬝ᵥ Y := by
-- proof
  simp [GetElem.getElem]
  rw [Dot.eq.SumMul.resize]
  erw [GetSum_2.eq.SumGet__1.fin (i := ⟨i, by grind⟩)]
  erw [Dot.eq.GetSumMul.resize]
  erw [GetSum_2.eq.SumGet__1.fin (i := ⟨0, by grind⟩)]
  apply Eq.of.SEq
  apply SEqSumS.of.SEq
  repeat rw [@Tensor.GetMul.eq.MulGetS.fin]
  apply SEqMulS.of.SEq.SEq
  <;> erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (s' := [1, k', k ⊔ n']) (i := ⟨0, by grind⟩) (by grind) (by grind)]
  <;> conv_lhs => erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (s' := [n, k', k ⊔ n']) (i := ⟨i, by grind⟩) (by grind) (by grind)];
  <;> apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
  ·
    erw [GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtVal_0.fin (by grind) (by grind)]
    conv_rhs => erw [GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtVal_0.fin (by grind) (by grind)]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqRepeatS.of.SEq
    erw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by grind) (by grind) (by grind)]
    conv_rhs => erw [GetUnsqueeze.eq.Cast_UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.fin (by grind) (by grind) (by grind)]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEqUnsqueezeS.of.SEq
    erw [EqGetUnsqueeze_0.fin]
    apply GetResize.as.ResizeGet.of.GtGet_0.GtVal_0 (by grind) (by grind)
  ·
    erw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by grind) (by grind)]
    conv_rhs => erw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by grind) (by grind)]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    erw [Tensor.EqGetUnsqueeze_0.fin]
    erw [Tensor.EqGetUnsqueeze_0.nat.fin]
    rfl

private lemma ndarray_fx
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [n, k])
  (i : Fin n) :
-- imply
  (cast (congrArg (NDArray α) (by simp))
      (((X.resize (⟨1, by decide⟩ : Fin 2) (k ⊔ n')).unsqueeze 1).repeat ⟨1, by simp⟩ k')
    : NDArray α [n, k', k ⊔ n'])[i]
    ≃
  (cast (congrArg (NDArray α) (by simp))
      ((((X[i].resize (⟨0, by decide⟩ : Fin 1) (k ⊔ n')).unsqueeze 0).unsqueeze 1).repeat
        ⟨1, by simp⟩ k')
    : NDArray α [1, k', k ⊔ n'])[(0 : Fin 1)] := by
-- proof
  let K := k ⊔ n'
  let R := X.resize (⟨1, by decide⟩ : Fin 2) K
  let W := X[i].resize (⟨0, by decide⟩ : Fin 1) K
  let V := W.unsqueeze 0
  let U := V.unsqueeze 1
  have cL := GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
    (s' := [n, k', K]) (by simp) (by simp)
    ((R.unsqueeze 1).repeat ⟨1, by simp⟩ k') i
  have cR := GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
    (s' := [1, k', K]) (by simp) (by simp)
    (U.repeat ⟨1, by simp⟩ k') (0 : Fin 1)
  have l1 := GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.ndarray
    (s := [n, 1, K]) (d := (1 : Fin 3)) Nat.zero_lt_one i.isLt (R.unsqueeze 1) k'
  have l2 := GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray
    (d := 1) (i := i.val) (by simp) Nat.zero_lt_one i.isLt R
  have l3 := SEqRepeatS.of.SEq.Val.Eq.ndarray
    (s := [1, K]) (s' := [1, K]) (n := k') (n' := k') (d := (0 : Fin 2)) (d' := (0 : Fin 2)) rfl rfl l2
  have lchain := l1.trans l3
  have r1 := GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.ndarray
    (s := [1, 1, K]) (i := 0) (d := (1 : Fin 3)) Nat.zero_lt_one Nat.zero_lt_one U k'
  have r2 := GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray
    (s := [1, K]) (d := 1) (i := 0) (by simp) Nat.zero_lt_one Nat.zero_lt_one V
  have e0 := EqGetUnsqueeze_0.ndarray W
  have r3 :=
    r2.trans (SEqUnsqueezeS.of.SEq.Eq.ndarray (SEq.of.Eq e0) rfl)
  have r4 := SEqRepeatS.of.SEq.Val.Eq.ndarray
    (s := [1, K]) (s' := [1, K]) (n := k') (n' := k') (d := (0 : Fin 2)) (d' := (0 : Fin 2)) rfl rfl r3
  have rchain := r1.trans r4
  have hRW := GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray
    (s := [n, k]) (d := ⟨1, by simp⟩) (i := i.val) (by simp) i.isLt X K
  have uRW := SEqUnsqueezeS.of.SEq.Eq.ndarray (d := 0) (d' := 0) hRW rfl
  have cRW := SEqRepeatS.of.SEq.Val.Eq.ndarray
    (s := [1, K]) (s' := [1, K]) (n := k') (n' := k') (d := (0 : Fin 2)) (d' := (0 : Fin 2)) rfl rfl uRW
  apply cL.trans
  apply lchain.trans
  apply cRW.trans
  apply rchain.symm.trans
  exact cR.symm

private lemma ndarray_fy
  [Mul α] [Add α] [Zero α]
-- given
  (Y : NDArray α [n', k'])
  (i : Fin n) :
-- imply
  (cast (congrArg (NDArray α) (by simp))
      (((Y.resize (⟨0, by decide⟩ : Fin 2) (k ⊔ n')).T.unsqueeze 0).repeat
        ⟨0, by simp⟩ n)
    : NDArray α [n, k', k ⊔ n'])[i]
    ≃
  (cast (congrArg (NDArray α) (by simp))
      (((Y.resize (⟨0, by decide⟩ : Fin 2) (k ⊔ n')).T.unsqueeze 0).repeat
        ⟨0, by simp⟩ 1)
    : NDArray α [1, k', k ⊔ n'])[(0 : Fin 1)] := by
-- proof
  let K := k ⊔ n'
  let Yr := Y.resize (⟨0, by decide⟩ : Fin 2) K
  let Yt := Yr.T
  let B := Yt.unsqueeze 0
  have cL := GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
    (s' := [n, k', K]) (by simp) (by simp) (B.repeat ⟨0, by simp⟩ n) i
  have cR := GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
    (s' := [1, k', K]) (by simp) (by simp) (B.repeat ⟨0, by simp⟩ 1) (0 : Fin 1)
  have mL := GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
    (s := [1, k', K]) (n := n) (i := i.val)
    (by simp) (by simp) B
  simp [Nat.mod_one] at mL
  have e0 := EqGetUnsqueeze_0.ndarray Yt
  have lchain := mL.trans (SEq.of.Eq e0)
  have mR := GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
    (s := [1, k', K]) (n := 1) (i := 0)
    (by simp) (by simp) B
  simp at mR
  have rchain := mR.trans (SEq.of.Eq e0)
  apply cL.trans
  apply lchain.trans
  apply rchain.symm.trans
  exact cR.symm

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [n, k])
  (Y : NDArray α [n', k'])
  (i : Fin n) :
-- imply
  (X ⬝ᵥ Y)[i] = X[i] ⬝ᵥ Y := by
-- proof
  rw [Dot.eq.SumMul.ndarray_resize]
  erw [GetSum_2.eq.SumGet__1.ndarray (i := i)]
  erw [Dot.eq.GetSumMul.ndarray_resize]
  apply Eq.of.SEq
  refine SEq.trans ?_
    (GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.ndarray
      (d := 2) (i := 0) (s := [1, k', k ⊔ n'])
      (by simp) (by simp) (by simp) _).symm
  apply SEqSumS.of.SEq.ndarray (i := 1)
  exact SEq.SEq.SEq.SEqBFnS (ndarray_fx X i) (ndarray_fy Y i) (· * ·)


attribute [local semireducible] List.prod


private lemma une_x
  [Mul α] [Add α] [Zero α]
  (X : Tensor α [n, k])
  (i : Fin n)
  (n' : ℕ) :
  (((X.resize (⟨1, by decide⟩ : Fin 2) (k ⊔ n')).unsqueeze 1).get ⟨i, by simp; exact i.isLt⟩).get ⟨0, by
    have hlenU := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
      (s := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
      (by simp) i.isLt ((X.resize 1 (k ⊔ n')).unsqueeze 1)
    simp [List.set, List.insertIdx] at hlenU
    simp [hlenU]⟩
    ≃
  (X.get ⟨i, i.isLt⟩).resize (⟨0, by decide⟩ : Fin 1) (k ⊔ n') := by
  have hlenU := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
    (s := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
    (by simp) i.isLt ((X.resize 1 (k ⊔ n')).unsqueeze 1)
  simp [List.set, List.insertIdx] at hlenU
  apply (SEqGetS.of.SEq.GtLength (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlenU.symm)
    (GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0
      (s := ([n, k].set 1 (k ⊔ n')))
      (by simp) (by simp) i.isLt
      (X.resize 1 (k ⊔ n')))).trans
  simp
  have hu0 := EqGetUnsqueeze_0.fin ((X.resize ⟨1, by simp⟩ (k ⊔ n')).get ⟨i, by simp; exact i.isLt⟩)
  simp [GetElem.getElem] at hu0 ⊢
  rw [hu0]
  have hr := GetResize.as.ResizeGet.of.GtGet_0.GtVal_0
    (s := [n, k]) (d := ⟨1, by simp⟩) (i := i.val)
    (by simp) i.isLt X (k ⊔ n')
  simpa [GetElem.getElem] using hr

private lemma ndarray_une_x
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [n, k])
  (i : Fin n)
  (n' : ℕ) :
-- imply
  (((X.resize (⟨1, by decide⟩ : Fin 2) (k ⊔ n')).unsqueeze 1).get i).get (0 : Fin 1)
    ≃
  (X.get i).resize (⟨0, by decide⟩ : Fin 1) (k ⊔ n') := by
-- proof
  have hlenU := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1.ndarray
    (s := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
    (by simp) i.isLt ((X.resize 1 (k ⊔ n')).unsqueeze 1)
  simp [List.set, List.insertIdx] at hlenU
  apply (SEqGetS.of.SEq.GtLength.ndarray (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlenU.symm)
    (GetUnsqueeze.as.UnsqueezeGet.of.GtGet_0.Gt_0.GtLength_0.ndarray
      (s := ([n, k].set 1 (k ⊔ n')))
      (by simp) (by simp) i.isLt
      (X.resize 1 (k ⊔ n')))).trans
  simp
  have hu0 := EqGetUnsqueeze_0.ndarray
    ((X.resize ⟨1, by simp⟩ (k ⊔ n')).get ⟨i.val, i.isLt⟩)
  simp [GetElem.getElem] at hu0 ⊢
  erw [hu0]
  exact GetResize.as.ResizeGet.of.GtGet_0.GtVal_0.ndarray
    (s := [n, k]) (d := ⟨1, by simp⟩) (i := i.val)
    (by simp) i.isLt X (k ⊔ n')

private lemma une_y
  [Mul α] [Add α] [Zero α]
  (Y : Tensor α [n'])
  (i : Fin n)
  (k : ℕ) :
  ((((cast (congrArg (Tensor α) (by simp)) ((((Y.resize (⟨0, by decide⟩ : Fin 1) (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ n) : Tensor α [n, 1, k ⊔ n'])).get ⟨i, by simp; exact i.isLt⟩).get ⟨0, by
    have hlenC := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
      (s := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
      (by simp) i.isLt
      (cast (congrArg (Tensor α) (by simp)) ((((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ n))
    simp [List.set, List.insertIdx] at hlenC
    simp [hlenC]⟩)
    ≃
  Y.resize (⟨0, by decide⟩ : Fin 1) (k ⊔ n') := by
  have hc := GetCast.as.Get.of.Eq.GtLength_0.fin
    (s' := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
    (by simp) (by simp)
    ((((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ n)
    ⟨i, by simp⟩
  have hlenC := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
    (s := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
    (by simp) i.isLt
    (cast (congrArg (Tensor α) (by simp)) ((((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ n))
  simp [List.set, List.insertIdx] at hlenC
  apply (SEqGetS.of.SEq.GtLength (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlenC.symm) hc).trans
  let Yuu := ((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0
  have hr0 := GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.fin
    (s := [1, 1, k ⊔ n']) (n := n) (i := i.val)
    (by simp) (by simp) Yuu
  simp [Nat.mod_one] at hr0
  have hlenR := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
    (s := [1, 1, k ⊔ n'].set 0 (n * [1, 1, k ⊔ n'][0]))
    (by simp) (by simp; exact i.isLt) (Yuu.repeat ⟨0, by simp⟩ n)
  simp [List.set] at hlenR
  apply (SEqGetS.of.SEq.GtLength (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlenR.symm) hr0).trans
  simp [Yuu]
  have hu1 := EqGetUnsqueeze_0.fin ((Y.resize 0 (k ⊔ n')).unsqueeze 0)
  have hlenU1 := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
    (s := (([n'].set 0 (k ⊔ n')).insertIdx 0 1).insertIdx 0 1)
    (i := 0)
    (by simp) (by simp)
    (((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0)
  simp [List.set, List.insertIdx] at hlenU1
  apply (SEqGetS.of.SEq.GtLength (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlenU1.symm) (SEq.of.Eq hu1)).trans
  apply SEq.of.Eq
  apply EqGetUnsqueeze_0.fin

private lemma ndarray_une_y
  [Mul α] [Add α] [Zero α]
-- given
  (Y : NDArray α [n'])
  (i : Fin n)
  (k : ℕ) :
-- imply
  ((cast (congrArg (NDArray α) (by simp))
      ((((Y.resize (⟨0, by decide⟩ : Fin 1) (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat
        ⟨0, by simp⟩ n) : NDArray α [n, 1, k ⊔ n']).get i).get (0 : Fin 1)
    ≃
  Y.resize (⟨0, by decide⟩ : Fin 1) (k ⊔ n') := by
-- proof
  have hc := GetCast.as.Get.of.Eq.GtLength_0.ndarray_right
    (s' := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
    (by simp) (by simp)
    ((((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ n)
    i
  have hlenC := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1.ndarray
    (s := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
    (by simp) i.isLt
    (cast (congrArg (NDArray α) (by simp))
      ((((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ n))
  simp [List.set, List.insertIdx] at hlenC
  apply (SEqGetS.of.SEq.GtLength.ndarray (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlenC.symm) hc).trans
  let Yuu := ((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0
  have hr0 := GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
    (s := [1, 1, k ⊔ n']) (n := n) (i := i.val)
    (by simp) (by simp) Yuu
  simp [Nat.mod_one] at hr0
  have hlenR := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1.ndarray
    (s := [1, 1, k ⊔ n'].set 0 (n * [1, 1, k ⊔ n'][0]))
    (by simp) (by simp; exact i.isLt) (Yuu.repeat ⟨0, by simp⟩ n)
  simp [List.set] at hlenR
  apply (SEqGetS.of.SEq.GtLength.ndarray (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlenR.symm) hr0).trans
  simp [Yuu]
  have hu1 := EqGetUnsqueeze_0.ndarray ((Y.resize 0 (k ⊔ n')).unsqueeze 0)
  have hlenU1 := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1.ndarray
    (s := (([n'].set 0 (k ⊔ n')).insertIdx 0 1).insertIdx 0 1)
    (i := 0)
    (by simp) (by simp)
    (((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0)
  simp [List.set, List.insertIdx] at hlenU1
  apply (SEqGetS.of.SEq.GtLength.ndarray (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlenU1.symm)
    (SEq.of.Eq hu1)).trans
  apply SEq.of.Eq
  apply EqGetUnsqueeze_0.ndarray

@[path, fin]
private lemma une
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α [n, k])
  (Y : Tensor α [n'])
  (i : Fin n) :
-- imply
  (X ⬝ᵥ Y)[i]'(GtLengthDot.of.LeLengthS.Ne_Nil (by simp) (by simp) X Y i) = X[i] ⬝ᵥ Y := by
-- proof
  simp [GetElem.getElem]
  have h := Dot.eq.SelectSumMul.resize X Y
  dsimp at h
  have hget := Get.of.Eq.GtLength_0
    (s := List.matmul_shape [n, k] [n'])
    (by simp [List.matmul_shape])
    h
    ⟨i, by simp [List.matmul_shape]⟩
  simp at hget
  rw [hget]
  apply Eq.of.SEq
  let P := (X.resize 1 (k ⊔ n')).unsqueeze 1 * cast (congrArg (Tensor α) (by simp)) ((((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ n)
  let S := P.sum 2
  have hsel := GetSelect_1.as.Get.of.Lt.GtGet_0.GtLength_0
    (i := 0) (j := i.val)
    (s := ((([n, k].set 1 (k ⊔ n')).insertIdx 1 1).eraseIdx 2).tail)
    (by simp) (by simp) i.isLt S
  apply hsel.trans
  have hdot := Dot.eq.SumMulResizeS_0 (X.get ⟨i, i.isLt⟩) Y
  dsimp at hdot
  refine SEq.trans ?_ (SEq.of.Eq hdot.symm)
  have hsum1 := GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.fin
    (d := 2) (i := i.val)
    (s := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
    (by simp) (by simp) i.isLt P
  have hlen1 := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1
    (s := ((([n, k].set 1 (k ⊔ n')).insertIdx 1 1).eraseIdx 2))
    (by simp) i.isLt (P.sum 2)
  simp [List.set, List.insertIdx, List.eraseIdx] at hlen1
  apply (SEqGetS.of.SEq.GtLength (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlen1.symm) hsum1).trans
  have hsum0 := GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.fin
    (d := 1) (i := 0)
    (by simp) (by simp) (by simp)
    (P.get ⟨i, i.isLt⟩)
  apply hsum0.trans
  apply SEqSumS.of.SEq
  simp
  erw [Tensor.GetMul.eq.MulGetS.fin]
  erw [Tensor.GetMul.eq.MulGetS.fin]
  apply SEqMulS.of.SEq.SEq
  · exact une_x X i n'
  · exact une_y Y i k

@[path]
private lemma ndarray_une
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [n, k])
  (Y : NDArray α [n'])
  (i : Fin n) :
-- imply
  (X ⬝ᵥ Y)[i] = X[i] ⬝ᵥ Y := by
-- proof
  simp [GetElem.getElem]
  have h := Dot.eq.SelectSumMul.ndarray_resize X Y
  dsimp at h
  have hget := Get.of.Eq.GtLength_0.ndarray
    (s := List.matmul_shape [n, k] [n'])
    (by simp [List.matmul_shape])
    h
    ⟨i.val, by simp [List.matmul_shape]⟩
  simp at hget
  rw [hget]
  apply Eq.of.SEq
  let P := (X.resize 1 (k ⊔ n')).unsqueeze 1 * cast (congrArg (NDArray α) (by simp)) ((((Y.resize 0 (k ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ n)
  let S := P.sum 2
  apply (GetSelect_1.as.Get.of.Lt.GtGet_0.GtLength_0.ndarray
    (i := 0) (j := i.val)
    (s := ((([n, k].set 1 (k ⊔ n')).insertIdx 1 1).eraseIdx 2).tail)
    (by simp) (by simp) i.isLt S).trans
  have hdot := Dot.eq.SumMulResizeS_0.ndarray (X.get i) Y
  dsimp at hdot
  refine SEq.trans ?_ (SEq.of.Eq hdot.symm)
  have hsum1 := GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.ndarray
    (d := 2) (i := i.val)
    (s := (([n, k].set 1 (k ⊔ n')).insertIdx 1 1))
    (by simp) (by simp) i.isLt P
  have hlen1 := LengthGet.eq.Get_0.of.GtGet_0.GtLength_1.ndarray
    (s := ((([n, k].set 1 (k ⊔ n')).insertIdx 1 1).eraseIdx 2))
    (by simp) i.isLt (P.sum 2)
  simp [List.set, List.insertIdx, List.eraseIdx] at hlen1
  apply (SEqGetS.of.SEq.GtLength.ndarray
    (Nat.lt_of_lt_of_eq Nat.zero_lt_one hlen1.symm) hsum1).trans
  apply (GetSum.as.SumGet.of.GtGet_0.Gt_0.GtLength.ndarray
    (d := 1) (i := 0)
    (by simp) (by simp) (by simp)
    (P.get ⟨i.val, i.isLt⟩)).trans
  apply SEqSumS.of.SEq.ndarray
  exact SEq.SEq.SEq.SEqBFnS
    (ndarray_une_x X i n') (ndarray_une_y Y i k) (· * ·)


-- created on 2026-01-05
-- updated on 2026-12-26
