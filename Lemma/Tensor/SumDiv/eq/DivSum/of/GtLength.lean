import Lemma.Nat.Any_Eq_AddMul
import Lemma.Nat.Div.eq.HDiv
import Lemma.Tensor.DataDiv.eq.DivData
import Lemma.Tensor.DataSum_0.as.SumSplitAtData
import Lemma.Tensor.SEq.is.SEqDataS.of.Eq
import Lemma.Tensor.Sum.as.OfVectorMapToVector.of.GtLength_0
import Lemma.Tensor.ToVectorDiv.eq.DivToVector_Reshape
import Lemma.Vector.CastSum.eq.DivCastSumSplitAt_1
import Def.Data.Tensor.Defs.Part3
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
  have hgo : ∀ (k : ℕ) (f : Fin k → α) (c : α),
      NDArray.sum.go k ((fun x => Div.div x c) ∘ f) = Div.div (NDArray.sum.go k f) c := by
    intro k
    induction k with
    | zero =>
      intro f c
      simp [NDArray.sum.go.eq_1, Div.eq.HDiv, zero_div]
    | succ k ih =>
      intro f c
      let f' (a : Fin k) : α := f ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩
      have ih' : NDArray.sum.go k ((fun x => Div.div x c) ∘ f') = Div.div (NDArray.sum.go k f') c :=
        ih f' c
      simp only [Function.comp_def] at ih'
      rw [NDArray.sum.go.eq_2, NDArray.sum.go.eq_2]
      simp only [Function.comp_apply]
      rw [ih']
      simp only [Div.eq.HDiv]
      rw [add_div]
  apply congrArg NDArray.mk
  funext i
  change ((X / n).sum dim).data i =
    (X.sum dim).data i / n.data ⟨0, by simp⟩
  rw [NDArray.sum.eq_1 (X / n) dim, NDArray.sum.eq_1 X dim]
  simp only [dite_eq_left h, HDiv.hDiv]
  if hs : (s.drop (dim + 1)).prod = 0 then
    simp only [dite_eq_left hs]
    simp [Div.eq.HDiv]
  else
    simp only [dite_eq_right hs]
    exact hgo s[dim] _ (n.data ⟨0, by simp⟩)


-- created on 2025-09-25
-- updated on 2026-12-23
