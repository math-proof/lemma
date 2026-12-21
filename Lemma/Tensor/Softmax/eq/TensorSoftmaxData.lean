import Lemma.Nat.EqMod_1'0
import Lemma.Tensor.DataCast.eq.Cast_Data.of.Eq
import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Tensor.EqGetUnsqueeze_0
import Lemma.Tensor.GetData.eq.GetDataGet.of.Lt
import Lemma.Tensor.GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0
import Lemma.Vector.Div.eq.Div_Replicate
import Def.Data.Tensor.Softmax
import Def.Function.Function
open Bool List Nat Tensor Vector Exp


@[path]
private lemma main
  [Exp α]
-- given
  (X : Tensor α [n]) :
-- imply
  X.softmax = ⟨X.data.softmax⟩ := by
-- proof
  let ⟨X⟩ := X
  unfold Tensor.softmax
  unfold List.Vector.softmax
  apply Eq.of.EqDataS
  rw [DataDiv.eq.DivDataS]
  simp [DataExp.eq.ExpData]
  erw [Div.eq.Div_Replicate]
  apply Eq.Eq.UFn _ (exp X / ·)
  ext i
  simp
  unfold Tensor.keepdim
  simp
  erw [DataCast.eq.Cast_Data.of.Eq (by simp)]
  erw [GetCast.eq.Get.of.Eq.fin (by simp)]
  erw [GetData.eq.GetDataGet.of.Lt.fin (by grind)]
  have := GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by simp) (by simp; omega) (((exp (⟨X⟩ : Tensor α [n])).sum 0).unsqueeze 0) (i := i) (n := n)
  simp at this
  erw [this]
  simp [EqMod_1'0]
  have := EqGetUnsqueeze_0.fin ((exp (⟨X⟩ : Tensor α [n])).sum 0)
  simp at this
  simp [this]
  erw [DataSum_0.eq.SumSplitAtData]
  simp [DataExp.eq.ExpData]
  unfold List.Vector.splitAt
  have h_eq := Prod.eq.MulProdS [n] 1
  have := GetSum.eq.SumMapGet.val (cast (congrArg (List.Vector α) h_eq) (exp X)).unflatten ⟨0, by simp⟩
  simp at this
  erw [Vector.EqGetReplicate]
  simp only [GetElem.getElem] at this
  erw [this]
  apply congrArg
  ext i
  simp
  rw [GetUnflatten.eq.Get_AddMul.fin]
  simp
  rw [GetCast.eq.Get.of.Eq.fin (by simp)]
  rfl

@[path]
private lemma ndarray
  [Exp α]
-- given
  (X : NDArray α [n]) :
-- imply
  X.softmax = ⟨X.data.softmax⟩ := by
-- proof
  apply congrArg NDArray.mk
  funext i
  simp only [Function.softmax]
  have hkeep : ∀ Y : NDArray α [n],
      (NDArray.keepdim (s := [n]) (dim := 0) (Y.sum 0)).data i =
      (Y.sum 0).data ⟨0, by simp⟩ := by
    intro Y
    unfold NDArray.keepdim
    split_ifs with h
    ·
      have hcast {u v : List ℕ} (hs : u = v) (P : NDArray α u = NDArray α v)
        (X : NDArray α u) (j : Fin v.prod) :
        (cast P X).data j = X.data (Fin.cast (congrArg List.prod hs).symm j) := by
        rw [Subsingleton.elim P (congrArg (NDArray α) hs)]
        cases hs
        rfl
      have hcastF {u v : ℕ} (hs : u = v) (P : (Fin u → α) = (Fin v → α))
        (f : Fin u → α) (j : Fin v) :
        (cast P f) j = f ⟨j.val, by subst hs; exact j.isLt⟩ := by
        rw [Subsingleton.elim P (congrArg (fun k => Fin k → α) hs)]
        cases hs
        rfl
      have hs : (((([n].eraseIdx 0).insertIdx 0 1).set 0
          ([n][0]'(by simp) * (([n].eraseIdx 0).insertIdx 0 1)[0]'(by simp)))) = [n] := by
        simp
      rw [hcast hs]
      simp only [NDArray.repeat, NDArray.unsqueeze, NDArray.reshape]
      have hs2 : (([1].take 0).prod * (n * ([1].drop 0).prod)) = ([1].set 0 (n * [1][0])).prod := by
        simp
      erw [hcastF hs2]
      simp only [Function.flatten, Function.repeat, Function.replicate, Function.splitAt,
        List.eraseIdx_zero, List.tail_cons, List.prod_nil, List.prod_cons, Nat.mod_one]
      simp
    · exact absurd h (by simp)
  have hgo : ∀ (k : ℕ) (f : Fin k → α),
      NDArray.sum.go k f = ∑ j : Fin k, f[j] := by
    intro k
    induction k with
    | zero =>
      intro f
      simp [NDArray.sum.go.eq_1]
    | succ k ih =>
      intro f
      rw [NDArray.sum.go.eq_2, Fin.sum_univ_succ, ih]
      rfl
  have hsum : (NDArray.sum (Exp.exp X) 0).data ⟨0, by simp⟩ = Function.sum (Exp.exp X.data) := by
    rw [NDArray.sum.eq_1]
    rw [dite_eq_left (by simp : (0 : ℕ) < [n].length)]
    dsimp only
    rw [dite_eq_right (by simp : ¬ ([n].drop (0 + 1)).prod = 0)]
    rw [hgo]
    have hfun : Function.sum (Exp.exp X.data) =
        ∑ j : Fin [n][0], Exp.exp X.data (finCongr (by simp : [n][0] = [n].prod) j) := by
      rw [Function.sum, finsum_eq_sum_of_fintype]
      exact (Equiv.sum_comp (finCongr (by simp : [n][0] = [n].prod)) (Exp.exp X.data)).symm
    rw [hfun]
    apply Finset.sum_congr rfl
    intro j _
    change Exp.exp X.data _ = Exp.exp X.data _
    apply congrArg (Exp.exp X.data)
    apply Fin.ext
    simp only [finCongr_apply_coe]
    simp only [Fin.val_cast]
    simp [List.drop_succ_cons, List.prod_nil, Nat.div_one, Nat.mod_one]
  change Exp.exp X.data i / (NDArray.keepdim (s := [n]) (dim := 0) (NDArray.sum (Exp.exp X) 0)).data i =
    (Exp.exp X.data / Function.sum (Exp.exp X.data)) i
  rw [hkeep (Exp.exp X), hsum]
  rfl


-- created on 2025-10-11
-- updated on 2026-12-21
