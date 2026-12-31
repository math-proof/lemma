import Lemma.List.ProdEraseIdx.eq.MulProdS
import Lemma.Vector.CastCongrArgVector.eq.CastCongrArgVectorTransSymmLeft.SEq.Eq
import Lemma.Vector.MapCast.as.Map.of.Eq
import Lemma.Vector.MapAdd.eq.AddMap.of.All_EqUFnAdd
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.FlattenMap.eq.MapFlatten
import Lemma.Vector.MapMap.eq.Map_Comp
import Lemma.Vector.MapSum.eq.SumMap.of.All_EqUFnAdd
import Lemma.Vector.SplitAtMap.eq.MapSplitAt
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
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
  have hf0 : f 0 = 0 := by simpa using (h_f 0 0).symm
  have reduce {m : ℕ} (k : ℕ) (g : Fin k → Fin m → α) (j : Fin m) :
    (List.ofFn fun a b => f (g a b)).sum j = f ((List.ofFn g).sum j) := by
    induction k with
    | zero => simp [hf0]
    | succ k ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.sum_cons, List.sum_cons, Pi.add_apply,
        Pi.add_apply, h_f]
      exact congrArg (_ + ·) (ih (fun a => g a.succ))
  have transport {a b : ℕ} (e : a = b) (x : Fin a → α) (y : Fin a → β)
    (hx : (Fin a → α) = (Fin b → α)) (hy : (Fin a → β) = (Fin b → β))
    (hxy : ∀ j, y j = f (x j)) (j : Fin b) :
    cast hy y j = f (cast hx x j) := by
    subst b
    exact hxy j
  apply congrArg NDArray.mk
  funext j
  change ((X.map f).sum i).data j = f ((X.sum i).data j)
  unfold NDArray.sum Function.sumAxis
  dsimp only
  refine transport (by simp; grind) _ _ _ _ (fun k => ?_) j
  unfold Function.flatten Function.map
  exact reduce _ _ _


-- created on 2026-08-08
-- updated on 2026-12-29
