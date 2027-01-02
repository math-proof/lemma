import Def.ListNat.SimeqSize_FinProd
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength
import Lemma.Tensor.EqData0'0
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.EqSplitAt0_0
import Lemma.Vector.EqMap0_0.of.EqUFn_0
import Lemma.Vector.Resize0.eq.Zero
import Lemma.Vector.Flatten0.eq.Zero
import Def.Tensor.Tensor_Set.Nat.FinLength
open Tensor Vector


@[path]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (d : Fin s.length) (n : ℕ) :
-- imply
  (0 : Tensor α s).resize d n = 0 := by
-- proof
  apply Eq.of.EqDataS
  simp only [Tensor.resize, EqData0'0, EqSplitAt0_0]
  rw [EqMap0_0.of.EqUFn_0
    (fun x : List.Vector α (s.drop d).prod =>
      x.resize (n * (s.drop d.succ).prod)) (Resize0.eq.Zero _ _)]
  simp [Flatten0.eq.Zero]
  rw [EqCast_0'0.of.Eq (by simp [List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength])]

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (d : Fin s.length) (n : ℕ) :
-- imply
  (0 : NDArray α s).resize d n = 0 := by
-- proof
  apply congrArg NDArray.mk
  let r := n * (s.drop d.succ).prod
  let rows := Function.splitAt (0 : Fin s.prod → α) d
  have hprod := List.MulProd_Mul_Prod.eq.ProdSet.of.GtLength d.isLt n
  have hzero (j : Fin (s.take d).prod) : rows j = 0 := by
    funext k
    rfl
  have hresize (j : Fin (s.take d).prod) : Function.resize (rows j) r = 0 := by
    rw [hzero j]
    have hrep : Function.flatten (Function.replicate (r / (s.drop d).prod)
        (0 : Fin (s.drop d).prod → α)) = 0 := by
      funext i
      simp [Function.flatten, Function.replicate]
    have happ {a b c : ℕ} (h : a + b = c) :
      cast (congrArg (fun k => Fin k → α) h)
        ((0 : Fin a → α) ++ (0 : Fin b → α)) = 0 := by
      subst c
      funext i
      change Fin.append (0 : Fin a → α) (0 : Fin b → α) i = 0
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right] <;> rfl
    simp only [Function.resize, Function.repeat]
    rw [hrep]
    exact happ (Nat.EqAddMulDiv r (s.drop d).prod)
  change cast (congrArg (fun k => Fin k → α) hprod)
      (Function.flatten (fun j => Function.resize (rows j) r)) = 0
  simp only [hresize]
  have hflat : Function.flatten
    (0 : Fin (s.take d).prod → Fin r → α) = 0 := by
    funext i
    simp [Function.flatten]
  have hcast {m : ℕ} (h : m = (s.set d n).prod) :
    cast (congrArg (fun k => Fin k → α) h) (0 : Fin m → α) = 0 := by
    cases h
    rfl
  change cast (congrArg (fun k => Fin k → α) hprod)
      (Function.flatten (0 : Fin (s.take d).prod → Fin r → α)) = 0
  rw [hflat]
  exact hcast hprod


-- created on 2026-09-16
-- updated on 2026-12-13
