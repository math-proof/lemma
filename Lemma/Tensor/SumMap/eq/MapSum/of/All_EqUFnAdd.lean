import Lemma.List.ProdEraseIdx.eq.MulProdS
import Lemma.Vector.CastCongrArgVector.eq.CastCongrArgVectorTransSymmLeft.SEq.Eq
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.MapAdd.eq.AddMap.of.All_EqUFnAdd
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapMap.eq.Map_Comp
import Lemma.Vector.MapSum.eq.SumMap.of.All_EqUFnAdd
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
open Tensor Vector Bool List


/--
attribute generated:
- [path](?lemma=Tensor.SumMap.eq.MapSum.of.All_EqUFnAdd)
- [comm](?lemma=Tensor.MapSum.eq.SumMap.of.All_EqUFnAdd)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
  [AddCancelCommMonoid β]
  {f : α → β}
-- given
  (h_f : ∀ a b, f (a + b) = f a + f b)
  (X : Tensor α s)
  (i : ℕ) :
-- imply
  (X.map f).sum i = (X.sum i).map f := by
-- proof
  apply Eq.of.EqDataS
  unfold Tensor.map Tensor.sum
  rw [SplitAtMap.eq.MapSplitAt X.data i f]
  rw [MapMap.eq.Map_Comp]
  conv_lhs =>
    pattern Function.comp _ _
    ext data
    simp only [Function.comp]
    rw [SplitAtMap.eq.MapSplitAt]
    rw [SumMap.eq.MapSum.of.All_EqUFnAdd (MapAdd.eq.AddMap.of.All_EqUFnAdd h_f)]
  rw [MapCast.eq.Cast_Map.of.Eq (by simp [ProdEraseIdx.eq.MulProdS])]
  apply CastCongrArgVector.eq.CastCongrArgVectorTransSymmLeft.SEq.Eq (by simp; grind)
  simp [MapFlatten.eq.FlattenMap]
  rfl

@[path, comm]
private lemma ndarray
  [AddCommMonoid α]
  [AddCancelCommMonoid β]
  {f : α → β}
-- given
  (h_f : ∀ a b, f (a + b) = f a + f b)
  (X : NDArray α s)
  (i : ℕ) :
-- imply
  (X.map f).sum i = (X.sum i).map f := by
-- proof
  have h_f0 : f 0 = 0 := by
    have h := h_f 0 0
    simp only [_root_.zero_add] at h
    apply add_left_cancel (a := f 0)
    rw [← h]
    simp
  have hgo_map : ∀ (k : ℕ) (g : Fin k → α),
      NDArray.sum.go k (f ∘ g) = f (NDArray.sum.go k g) := by
    intro k
    induction k with
    | zero =>
      intro g
      exact h_f0.symm
    | succ k ih =>
      intro g
      let g' (a : Fin k) : α := g ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩
      have ih' := ih g'
      simp only [Function.comp_def] at ih'
      simp only [NDArray.sum.go.eq_2, Function.comp_apply]
      rw [ih']
      exact (h_f _ _).symm
  apply congrArg NDArray.mk
  funext j
  change ((X.map f).sum i).data j = f ((X.sum i).data j)
  rw [NDArray.sum.eq_1, NDArray.sum.eq_1]
  if hdim : i < s.length then
    rw [dite_eq_left hdim, dite_eq_left hdim]
    dsimp only
    if hs : List.prod (s.drop (i + 1)) = 0 then
      simpa only [dite_eq_left hs] using h_f0.symm
    else
      rw [dite_eq_right hs, dite_eq_right hs]
      exact hgo_map _ _
  else
    rw [dite_eq_right hdim, dite_eq_right hdim]
    simp only [NDArray.map]
    rw [h_f, h_f0, _root_.add_zero]


-- created on 2026-08-08
-- updated on 2026-12-14
