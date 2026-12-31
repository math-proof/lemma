import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Def.Tensor.Tensor_AppendRotate_1Drop.Nat
import Def.Tensor.Tensor_Swap_SubLength_2Sub_1
import Def.Tensor.Tensor_Rotate.Nat
import Lemma.Tensor.EqData0'0
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.EqSplitAt0_0
import Lemma.Vector.Transpose0.eq.Zero
import Lemma.Vector.Flatten0.eq.Zero
open List Tensor Vector


@[path]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (k : ℕ) :
-- imply
  (0 : Tensor α s).rotate k = 0 := by
-- proof
  apply Eq.of.EqDataS
  simp only [Tensor.rotate]
  simp (config := { zeta := true }) [EqData0'0, EqSplitAt0_0,
    Transpose0.eq.Zero, Flatten0.eq.Zero]
  rw [EqCast_0'0.of.Eq (by rw [← List.prod_append, AppendDrop__Take.eq.Rotate])]

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (k : ℕ) :
-- imply
  (0 : NDArray α s).rotate k = 0 := by
-- proof
  apply congrArg NDArray.mk
  let j := k % s.length
  have hprod : (s.rotate k).prod = (s.drop j).prod * (s.take j).prod := by
    rw [Rotate.eq.AppendDrop__Take s k]
    simp [List.prod_append, j]
  have hflat : Function.flatten
    (fun a b => Function.splitAt (0 : Fin s.prod → α) j b a) = 0 := by
    funext i
    rfl
  have hcast {m : ℕ} (h : m = (s.rotate k).prod) :
    cast (congrArg (fun n => Fin n → α) h) (0 : Fin m → α) = 0 := by
    cases h
    rfl
  simp only [_root_.cast_cast]
  change cast (congrArg (fun n => Fin n → α) hprod.symm)
      (Function.flatten (fun a b => Function.splitAt (0 : Fin s.prod → α) j b a)) = 0
  rw [hflat]
  exact hcast hprod.symm


-- created on 2026-09-16
-- updated on 2026-12-17
