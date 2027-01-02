import Lemma.Vector.CastCongrArgVector.eq.CastCongrArgVectorTransSymmLeft.SEq.Eq
import Lemma.Tensor.Dot.eq.GetSumMul
import Lemma.Tensor.Dot.eq.SelectSumMul
import Lemma.Tensor.GetSum_2.eq.SumGet__1
import Lemma.Tensor.ResizeT_1.eq.TResize_0
import Lemma.Tensor.SEqSelectUnsqueeze.of.GeLength
import Lemma.Tensor.SelectCast.as.Select.of.Eq
import Lemma.Tensor.SelectMul.eq.MulSelectS
import Lemma.Tensor.SelectRepeat.as.RepeatSelect.of.Lt
import Lemma.Tensor.SelectSum.as.SumSelect.of.Gt
import Lemma.Tensor.SelectUnsqueeze.as.UnsqueezeSelect.of.Lt.GeLength
import Lemma.Tensor.UnsqueezeUnsqueeze_0
import Def.Tensor.Tensor_Set.Nat.FinLength
open Bool Nat Tensor Vector
set_option maxHeartbeats 500000


@[path]
private lemma main
  [CommMagma α] [AddCommMonoid α]
-- given
  (X : Tensor α [n, m])
  (Y : Tensor α [n]) :
-- imply
  Xᵀ ⬝ᵥ Y = Y ⬝ᵥ X := by
-- proof
  rw [Dot.eq.GetSumMul]
  conv_lhs => erw [Dot.eq.SelectSumMul]
  conv_lhs => erw [SelectSum.eq.Cast_SumSelect.of.Gt (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by grind⟩)]
  simp
  erw [GetSum_2.eq.SumGet__1.fin]
  apply Eq.of.SEq
  apply SEqSumS.of.SEq
  erw [SelectMul.eq.MulSelectS]
  erw [Tensor.GetMul.eq.MulGetS.fin]
  apply SEq.of.Eq
  rw [_root_.mul_comm]
  congr 1
  ·
    erw [SelectCast.eq.Cast_Select.of.Eq (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by grind⟩)]
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨0, by grind⟩) (by grind) (by grind)]
    apply CastCongrArgVector.eq.CastCongrArgVectorTransSymmLeft.SEq.Eq (by simp)
    erw [UnsqueezeUnsqueeze_0]
    erw [SelectRepeat.eq.Cast_RepeatSelect.of.Lt (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by simp⟩)]
    erw [GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtVal_0.fin (d := ⟨1, by simp⟩) (by simp) (by grind)]
    apply SEq.of.Eq
    apply CastCongrArgVector.eq.CastCongrArgVectorTransSymmLeft.SEq.Eq (by simp)
    simp
    apply SEq.of.Eq
    congr 1
    erw [SelectUnsqueeze.eq.Cast_UnsqueezeSelect.of.Lt.GeLength (by grind) (by grind) (i := ⟨0, by grind⟩)]
    simp
    erw [EqGetUnsqueeze_0.fin]
    have h := SelectUnsqueeze.eq.Cast.of.GeLength (s := [n]) (d := 0) (by simp) Y
    simp at h
    simp [h]
    apply Eq.of.SEq
    apply SEqCast.of.SEq.Eq (by simp)
    apply UnsqueezeCast.as.Unsqueeze.of.Eq (by simp)
  ·
    erw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by grind) (by grind)]
    have h := SelectUnsqueeze.eq.Cast.of.GeLength (s := [m, n]) (d := 1) (by simp) Xᵀ
    simp at h
    apply h.trans
    apply Eq.of.SEq
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEq.of.Eq
    erw [EqGetUnsqueeze_0.fin]

@[path]
private lemma ndarray
  [CommMagma α] [AddCommMonoid α]
-- given
  (X : NDArray α [n, m])
  (Y : NDArray α [n]) :
-- imply
  X.T ⬝ᵥ Y = Y ⬝ᵥ X := by
-- proof
  have hshape : [n, m].swap ([n, m].length - 2) ([n, m].length - 1) = [m, n] := by simp
  let XT : NDArray α [m, n] := cast (congrArg (NDArray α) hshape) X.T
  have hdot : X.T ⬝ᵥ Y = XT ⬝ᵥ Y := by
    dsimp [XT]
    cases hshape
    rfl
  rw [hdot]
  rw [Dot.eq.GetSumMul.ndarray]
  conv_lhs => erw [Dot.eq.SelectSumMul.ndarray]
  conv_lhs => erw [SelectSum.eq.Cast_SumSelect.of.Gt.ndarray (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by grind⟩)]
  with_reducible_and_instances simp
  let Yrep := ((Y.unsqueeze 0).unsqueeze 1).repeat ⟨1, by grind⟩ m
  set rhs : NDArray α [1, m] :=
    ((cast (congrArg (NDArray α) (show _ = [1, m, n] by simp)) Yrep * cast (congrArg (NDArray α) (show _ = [1, m, n] by simp)) ((X.T.unsqueeze 0).repeat ⟨0, by grind⟩ 1)).sum 2)
  have h0 : 0 < rhs.length := by simp [NDArray.length]
  have hget : rhs.get ⟨0, h0⟩ = rhs[(⟨0, h0⟩ : Fin rhs.length)] := rfl
  erw [hget]
  erw [GetSum_2.eq.SumGet__1.ndarray]
  apply Eq.of.SEq
  apply SEqSumS.of.SEq.ndarray
  erw [SelectMul.eq.MulSelectS.ndarray]
  erw [Tensor.GetMul.eq.MulGetS.ndarray]
  apply SEq.of.Eq
  apply eq_of_heq
  cases hshape
  apply heq_of_eq
  apply congrArg NDArray.mk
  funext i
  rw [_root_.mul_comm]
  congr 1
  ·
    dsimp [Yrep]
    apply congrFun (congrArg NDArray.data _) i
    erw [SelectCast.eq.Cast_Select.of.Eq.ndarray (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by grind⟩)]
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray (i := ⟨0, by grind⟩) (by grind) (by grind)]
    apply CastCongrArgVector.eq.CastCongrArgVectorTransSymmLeft.SEq.Eq (by simp)
    erw [UnsqueezeUnsqueeze_0.ndarray]
    erw [SelectRepeat.eq.Cast_RepeatSelect.of.Lt.ndarray (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by simp⟩)]
    have hR := GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.ndarray (d := ⟨1, by simp⟩) (i := 0) (by simp) (by grind) (((Y.unsqueeze 0).unsqueeze 0)) m
    refine SEq.trans ?_ hR.symm
    apply SEq.of.Eq
    have hsel :
      ((Y.unsqueeze 0).unsqueeze 0).select ⟨1, by simp⟩ ⟨0, by simp⟩ ≃
        ((Y.unsqueeze 0).unsqueeze 0)[0] := by
      erw [SelectUnsqueeze.eq.Cast_UnsqueezeSelect.of.Lt.GeLength.ndarray (by grind) (by grind) (i := ⟨0, by grind⟩)]
      simp
      erw [EqGetUnsqueeze_0.ndarray]
      have h := SelectUnsqueeze.eq.Cast.of.GeLength.ndarray (s := [n]) (d := 0) (by simp) Y
      simp at h
      simp [h]
      apply SEqCast.of.SEq.Eq (by simp)
      apply UnsqueezeCast.as.Unsqueeze.of.Eq.ndarray (by simp)
    have hrep :
      (((Y.unsqueeze 0).unsqueeze 0).select ⟨1, by simp⟩ ⟨0, by simp⟩).repeat ⟨0, by simp⟩ m ≃
        ((Y.unsqueeze 0).unsqueeze 0)[0].repeat ⟨0, by simp⟩ m :=
      SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp) hsel
    simp
    apply Eq.of.SEq
    refine SEq.trans ?_ hrep
    apply SEqCast.of.SEq.Eq (by simp)
    rfl
  ·
    apply congrFun (congrArg NDArray.data _) i
    have hs : [n, m].swap ([n, m].length - 2) ([n, m].length - 1) = [m, n] := by simp
    have hXT : X.T = cast (congrArg (NDArray α) hs.symm) XT := by
      dsimp [XT]
      cases hs
      rfl
    erw [hXT]
    erw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray (by grind) (by grind)]
    have h := SelectUnsqueeze.eq.Cast.of.GeLength.ndarray (s := [m, n]) (d := 1) (by simp) XT
    simp at h
    rw [h]
    apply Eq.of.SEq
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    apply SEq.of.Eq
    erw [EqGetUnsqueeze_0.ndarray]
    cases hs
    rfl

@[path]
private lemma resize
  [CommMagma α] [AddCommMonoid α]
-- given
  (X : Tensor α [n, m])
  (Y : Tensor α [n']) :
-- imply
  Xᵀ ⬝ᵥ Y = Y ⬝ᵥ X := by
-- proof
  rw [Dot.eq.GetSumMul.resize]
  erw [Dot.eq.SelectSumMul.resize]
  conv_lhs => erw [SelectSum.eq.Cast_SumSelect.of.Gt (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by grind⟩)]
  simp
  erw [GetSum_2.eq.SumGet__1.fin]
  apply Eq.of.SEq
  apply SEqSumS.of.SEq
  erw [SelectMul.eq.MulSelectS]
  erw [Tensor.GetMul.eq.MulGetS.fin]
  rw [_root_.mul_comm]
  apply Tensor.SEqMulS.of.SEq.SEq
  ·
    erw [SelectCast.eq.Cast_Select.of.Eq (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by grind⟩)]
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (i := ⟨0, by grind⟩) (by grind) (by grind)]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    erw [UnsqueezeUnsqueeze_0 (Y.resize 0 (n' ⊔ n))]
    erw [SelectRepeat.eq.Cast_RepeatSelect.of.Lt (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by simp⟩)]
    erw [GetRepeat.eq.Cast_RepeatGet.of.GtGet_0.GtVal_0.fin (d := ⟨1, by simp⟩) (by simp) (by grind)]
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    simp
    apply SEqRepeatS.of.SEq.Val.Eq (by simp) (by simp)
    erw [SelectUnsqueeze.eq.Cast_UnsqueezeSelect.of.Lt.GeLength (by grind) (by grind) (i := ⟨0, by grind⟩)]
    simp
    erw [EqGetUnsqueeze_0.fin]
    have h := SelectUnsqueeze.eq.Cast.of.GeLength (s := [n'].set 0 (n ⊔ n')) (d := 0) (by simp) (Y.resize 0 (n ⊔ n'))
    simp at h
    simp [h]
    apply SEqUnsqueezeS.of.SEq
    apply SEqCast.of.SEq.Eq (by simp)
    apply SEqResizeS.of.SEq.Val.Eq (by rw [Max.comm]) (by simp)
    rfl
  ·
    erw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by grind) (by grind)]
    have h := SelectUnsqueeze.eq.Cast.of.GeLength (d := 1) (by simp) (Xᵀ.resize ⟨1, by simp⟩ (n ⊔ n'))
    simp at h
    apply (SEq.of.Eq h).trans
    apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
    erw [EqGetUnsqueeze_0.fin]
    apply SEq.trans (b := Xᵀ.resize ⟨1, by simp⟩ (n' ⊔ n))
    ·
      apply SEqResizeS.of.SEq.Val.Eq (by rw [Max.comm]) (by simp) (by rfl)
    ·
      apply SEq.of.Eq
      apply ResizeT_1.eq.TResize_0

@[path]
private lemma ndarray_resize
  [CommMagma α] [AddCommMonoid α]
-- given
  (X : NDArray α [n, m])
  (Y : NDArray α [n']) :
-- imply
  X.T ⬝ᵥ Y = Y ⬝ᵥ X := by
-- proof
  have hshape : [n, m].swap ([n, m].length - 2) ([n, m].length - 1) = [m, n] := by simp
  let XT : NDArray α [m, n] := cast (congrArg (NDArray α) hshape) X.T
  have hdot : X.T ⬝ᵥ Y = XT ⬝ᵥ Y := by
    dsimp [XT]
    cases hshape
    rfl
  rw [hdot]
  rw [Dot.eq.GetSumMul.ndarray_resize]
  erw [Dot.eq.SelectSumMul.ndarray_resize]
  conv_lhs => erw [SelectSum.eq.Cast_SumSelect.of.Gt.ndarray (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by grind⟩)]
  with_reducible_and_instances simp
  let Yrep := (((Y.resize 0 (n' ⊔ n)).unsqueeze 0).unsqueeze 1).repeat ⟨1, by grind⟩ m
  set rhs : NDArray α [1, m] :=
    ((cast (congrArg (NDArray α) (show _ = [1, m, n' ⊔ n] by simp [Max.comm])) Yrep * cast (congrArg (NDArray α) (show _ = [1, m, n' ⊔ n] by simp [Max.comm])) (((X.resize 0 (n' ⊔ n)).T.unsqueeze 0).repeat ⟨0, by grind⟩ 1)).sum 2)
  have h0 : 0 < rhs.length := by simp [NDArray.length]
  have hget : rhs.get ⟨0, h0⟩ = rhs[(⟨0, h0⟩ : Fin rhs.length)] := rfl
  erw [hget]
  erw [GetSum_2.eq.SumGet__1.ndarray]
  apply Eq.of.SEq
  apply SEqSumS.of.SEq.ndarray
  erw [SelectMul.eq.MulSelectS.ndarray]
  erw [Tensor.GetMul.eq.MulGetS.ndarray]
  change SEq _ _
  cases hshape
  apply SEq.of.SEqDataS.Eq.ndarray (by simp [Max.comm])
  apply Vector.SEq.of.All_EqGetS.Eq.fun (h_n := by simp [Max.comm])
  intro i
  dsimp [Yrep]
  simp
  simp only [GetElem.getElem]
  refine Eq.trans (_root_.mul_comm _ _) ?_
  congr 1
  ·
    let YL :=
      (cast (congrArg (NDArray α) (show _ = [m, 1, n ⊔ n'] by simp))
        ((((Y.resize 0 (n ⊔ n')).unsqueeze 0).unsqueeze 0).repeat ⟨0, by simp⟩ m)).select
        ⟨1, by simp⟩ ⟨0, by simp⟩
    let YR :=
      (cast (congrArg (NDArray α) (show _ = [1, m, n' ⊔ n] by simp))
        ((((Y.resize 0 (n' ⊔ n)).unsqueeze 0).unsqueeze 1).repeat ⟨1, by simp⟩ m)).get
        ⟨0, by simp [NDArray.length]⟩
    have hY : YL ≃ YR := by
      dsimp [YL, YR]
      erw [SelectCast.eq.Cast_Select.of.Eq.ndarray (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by grind⟩)]
      let YRc :=
        cast (congrArg (NDArray α) (show _ = [1, m, n' ⊔ n] by simp))
          ((((Y.resize 0 (n' ⊔ n)).unsqueeze 0).unsqueeze 1).repeat ⟨1, by simp⟩ m)
      have hidx : YRc.get ⟨0, by simp [NDArray.length]⟩ =
          YRc[(⟨0, by simp [NDArray.length]⟩ : Fin YRc.length)] := rfl
      erw [hidx]
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray (i := ⟨0, by grind⟩) (by grind) (by grind)]
      apply CastCongrArg.as.CastCongrArg.SEq.Eq.Eq (by simp) (by simp)
      erw [UnsqueezeUnsqueeze_0.ndarray]
      erw [SelectRepeat.eq.Cast_RepeatSelect.of.Lt.ndarray (by grind) (d := ⟨1, by grind⟩) (i := ⟨0, by simp⟩)]
      have hR := GetRepeat.as.RepeatGet.of.GtGet_0.GtVal_0.ndarray
        (d := ⟨1, by simp⟩) (i := 0) (by simp) (by grind)
        (((Y.resize 0 (n' ⊔ n)).unsqueeze 0).unsqueeze 1) m
      change _ ≃ ((((Y.resize 0 (n' ⊔ n)).unsqueeze 0).unsqueeze 1).repeat ⟨1, by simp⟩ m)[0]
      refine SEq.trans ?_ hR.symm
      simp
      apply SEqCast.of.SEq.Eq (by simp)
      apply SEqRepeatS.of.SEq.Val.Eq.ndarray (by simp) (by simp)
      erw [SelectUnsqueeze.eq.Cast_UnsqueezeSelect.of.Lt.GeLength.ndarray (by grind) (by grind) (i := ⟨0, by grind⟩)]
      simp
      erw [EqGetUnsqueeze_0.ndarray]
      have h := SelectUnsqueeze.eq.Cast.of.GeLength.ndarray
        (s := [n'].set 0 (n ⊔ n')) (d := 0) (by simp) (Y.resize 0 (n ⊔ n'))
      simp at h
      simp [h]
      apply SEqUnsqueezeS.of.SEq.ndarray
      apply SEqCast.of.SEq.Eq (by simp)
      apply SEqResizeS.of.SEq.Val.Eq.ndarray (by rw [Max.comm]) (by simp)
      exact SEq.rfl Y
    have hsY : ([m, 1, n ⊔ n'].eraseIdx (⟨1, by simp⟩ : Fin 3).val) =
      [1, m, n' ⊔ n].tail := hY.1
    have hD := SEqDataS.of.SEq.Eq.ndarray hsY hY
    have hfun : YL.data ≍ YR.data := hD.2
    have hprod : [1, m, n' ⊔ n].tail.prod =
      ([m, 1, n ⊔ n'].eraseIdx (⟨1, by simp⟩ : Fin 3).val).prod :=
      (congrArg List.prod hsY).symm
    have hdata : YL.data = cast (congrArg (fun k => Fin k → α) hprod) YR.data :=
      eq_of_heq (hfun.trans (cast_heq _ YR.data).symm)
    change YL.data _ = YR.data _
    rw [hdata]
    have hcast {L M : ℕ} (h : M = L) (f : Fin M → α) (k : Fin L) :
      cast (congrArg (fun q => Fin q → α) h) f k = f (Fin.cast h.symm k) := by
      cases h
      rfl
    apply hcast
    simp [Max.comm]
  ·
    let XL := ((XT.resize ⟨1, by simp⟩ (n ⊔ n')).unsqueeze 1).select ⟨1, by simp⟩ ⟨0, by simp⟩
    let XR :=
      (cast (congrArg (NDArray α) (show _ = [1, m, n' ⊔ n] by simp [Max.comm]))
        (((X.resize 0 (n' ⊔ n)).T.unsqueeze 0).repeat ⟨0, by simp⟩ 1)).get
        ⟨0, by simp [NDArray.length]⟩
    have hX : XL ≃ XR := by
      dsimp [XL, XR]
      let XRc :=
        cast (congrArg (NDArray α) (show _ = [1, m, n' ⊔ n] by simp [Max.comm]))
          (((X.resize 0 (n' ⊔ n)).T.unsqueeze 0).repeat ⟨0, by simp⟩ 1)
      have hidx : XRc.get ⟨0, by simp [NDArray.length]⟩ =
          XRc[(⟨0, by simp [NDArray.length]⟩ : Fin XRc.length)] := rfl
      erw [hidx]
      erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray (i := ⟨0, by simp⟩) (by simp) (by simp [Max.comm])]
      apply SEq.trans (b := (((X.resize 0 (n' ⊔ n)).T.unsqueeze 0).repeat ⟨0, by simp⟩ 1)[0])
      ·
        have hRep := GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
          (n := 1) (i := 0) (by simp) (by simp)
          (((X.resize 0 (n' ⊔ n)).T.unsqueeze 0))
        simp at hRep
        refine SEq.trans ?_ hRep.symm
        have h := SelectUnsqueeze.eq.Cast.of.GeLength.ndarray
          (d := 1) (by simp) (XT.resize ⟨1, by simp⟩ (n ⊔ n'))
        simp at h
        apply (SEq.of.Eq h).trans
        apply SEqCast.of.SEq.Eq (by simp)
        erw [EqGetUnsqueeze_0.ndarray]
        apply SEq.trans (b := X.T.resize ⟨1, by simp⟩ (n ⊔ n'))
        ·
          apply SEqResizeS.of.SEq.Val.Eq.ndarray (X := XT) (X' := X.T)
            (d := ⟨1, by simp⟩) (d' := ⟨1, by simp⟩) (n := n ⊔ n') (n' := n ⊔ n')
          ·
            simp
          ·
            simp
          ·
            dsimp [XT]
            apply SEqCast.of.SEq.Eq (by simp)
            exact SEq.rfl _
        apply (SEqResizeS.of.SEq.Val.Eq.ndarray (X := X.T) (X' := X.T)
          (d := ⟨1, by simp⟩) (d' := ⟨1, by simp⟩) (n := n ⊔ n') (n' := n' ⊔ n)
          (by rw [Max.comm]) (by simp) (SEq.rfl _)).trans
        apply SEq.of.Eq
        have hRT := ResizeT_1.eq.TResize_0.ndarray X (n' ⊔ n)
        have hdim : X.resize 0 (n' ⊔ n) = X.resize ⟨0, by grind⟩ (n' ⊔ n) := rfl
        rwa [hdim]
      ·
        apply SEq.symm
        apply SEqCast.of.SEq.Eq (by simp [Max.comm])
        exact SEq.rfl _
    have hsX : ((([m, n].set (⟨1, by simp⟩ : Fin 2).val) (n ⊔ n')).insertIdx 1 1).eraseIdx
      (⟨1, by simp⟩ : Fin 3).val = [1, m, n' ⊔ n].tail := hX.1
    have hDX := SEqDataS.of.SEq.Eq.ndarray hsX hX
    have hfunX : XL.data ≍ XR.data := hDX.2
    have hprodX : [1, m, n' ⊔ n].tail.prod =
      (((( [m, n].set (⟨1, by simp⟩ : Fin 2).val) (n ⊔ n')).insertIdx 1 1).eraseIdx
        (⟨1, by simp⟩ : Fin 3).val).prod :=
      (congrArg List.prod hsX).symm
    have hdataX : XL.data = cast (congrArg (fun k => Fin k → α) hprodX) XR.data :=
      eq_of_heq (hfunX.trans (cast_heq _ XR.data).symm)
    change XL.data _ = XR.data _
    rw [hdataX]
    have hcastX {L M : ℕ} (h : M = L) (f : Fin M → α) (k : Fin L) :
      cast (congrArg (fun q => Fin q → α) h) f k = f (Fin.cast h.symm k) := by
      cases h
      rfl
    apply hcastX
    simp [Max.comm]


-- created on 2026-07-30
-- updated on 2026-12-29
