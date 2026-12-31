import Lemma.Nat.Any_Eq_AddMul
import Lemma.Nat.Div.eq.HDiv
import Lemma.Tensor.DataDiv.eq.DivData
import Lemma.Tensor.DataSum_0.as.SumSplitAtData
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.Sum.as.OfVectorMapToVector.of.GtLength_0
import Lemma.Tensor.ToVectorDiv.eq.DivToVector_Reshape
import Lemma.Vector.CastSum.eq.DivCastSumSplitAt_1
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
open Bool Nat Tensor Vector


@[path]
private lemma main
  [DivisionSemiring α]
-- given
  (h : s.length > dim)
  (X : Tensor α s)
  (n : Tensor α []) :
-- imply
  (X / n).sum dim = X.sum dim / n := by
-- proof
  induction dim generalizing X s with
  | zero =>
    apply Eq.of.EqDataS
    erw [DataSum_0.eq.Cast_SumSplitAtData]
    conv_rhs => erw [DataDiv.eq.DivData]
    conv_rhs => erw [DataSum_0.eq.Cast_SumSplitAtData]
    have := CastSum.eq.DivCastSumSplitAt_1 X.data n.data[0]
    simp at this
    let ⟨data⟩ := X
    simp at this
    simpa
  | succ dim ih =>
    erw [Sum.eq.Cast_OfVectorMapToVector.of.GtLength_0 (by grind)]
    apply EqCast.of.SEq
    match s with
    | .nil =>
      contradiction
    | s₀ :: s =>
      rw [ToVectorDiv.eq.DivToVector_Reshape]
      simp [HDiv.hDiv]
      apply SEq.of.SEqDataS.Eq (by grind)
      simp [Div.eq.HDiv]
      simp at h
      have h_sum : ∀ x : Tensor α s, (x / n.reshape s (by simp)).sum dim = x.sum dim / n := fun x => by
        simpa [Div_Reshape.eq.Div] using ih h x
      erw [MapMap.eq.Map_Comp]
      conv_lhs =>
        arg 1
        arg 1
        arg 1
        ext x
        simp
      erw [funext h_sum]
      unfold Tensor.OfVector
      simp
      erw [MapMap.eq.Map_Comp]
      conv_lhs =>
        arg 1
        arg 1
        ext x
        simp
      apply SEq.of.All_EqGetS.Eq.fin (by rfl)
      intro k
      erw [GetMap.eq.UFnGet.fin]
      let ⟨i, j, h_k⟩ := Any_Eq_AddMul k
      rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_k]
      erw [GetMap.eq.UFnGet.fin]
      simp
      erw [DataDiv.eq.DivData]
      rw [GetDiv.eq.DivGet.fin (a := n.data[0])]
      erw [GetToVector.eq.Get.fin]
      congr 1
      rw [Sum.eq.OfVectorMapToVector X dim]
      unfold Tensor.OfVector
      simp
      rw [GetFlatten.eq.Get.of.Eq_AddMul.fin h_k]
      repeat erw [GetMap.eq.UFnGet.fin]
      erw [GetToVector.eq.Get.fin]

@[path]
private lemma ndarray
  [DivisionSemiring α]
-- given
  (h : s.length > dim)
  (X : NDArray α s)
  (n : NDArray α []) :
-- imply
  (X / n).sum dim = X.sum dim / n := by
-- proof
  have reduce {m : ℕ} (k : ℕ) (g : Fin k → Fin m → α) (j : Fin m) (c : α) :
    (List.ofFn fun a b => g a b / c).sum j = (List.ofFn g).sum j / c := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons, Pi.add_apply,
        Pi.add_apply, add_div]
      exact congrArg (_ + ·) (ih (fun a => g a.succ))
  have transport {a b : ℕ} (e : a = b) (x : Fin a → α) (y : Fin a → α)
    (hx : (Fin a → α) = (Fin b → α)) (hy : (Fin a → α) = (Fin b → α))
    (hxy : ∀ j, y j = x j / n.data ⟨0, by simp⟩) (j : Fin b) :
    cast hy y j = cast hx x j / n.data ⟨0, by simp⟩ := by
    subst b
    exact hxy j
  apply congrArg NDArray.mk
  funext j
  change ((X / n).sum dim).data j = (X.sum dim).data j / n.data ⟨0, by simp⟩
  unfold NDArray.sum Function.sumAxis
  dsimp only
  refine transport (by simp; grind) _ _ _ _ (fun k => ?_) j
  unfold Function.flatten Function.map
  exact reduce _ _ _ _


-- created on 2025-09-25
-- updated on 2026-12-29
