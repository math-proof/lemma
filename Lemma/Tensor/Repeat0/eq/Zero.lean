import Def.Tensor.Tensor_Set.Nat.FinLength
import Lemma.Tensor.EqData0'0
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.EqSplitAt0_0
import Lemma.Vector.EqMap0_0.of.EqUFn_0
import Lemma.Vector.Repeat0.eq.Zero
import Lemma.Vector.Flatten0.eq.Zero
open Tensor Vector


@[path]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (d : Fin s.length) (n : ℕ) :
-- imply
  (0 : Tensor α s).repeat d n = 0 := by
-- proof
  apply Eq.of.EqDataS
  simp only [Tensor.repeat, EqData0'0, EqSplitAt0_0]
  rw [EqMap0_0.of.EqUFn_0 (fun x : List.Vector α (s.drop d).prod => x.repeat n) (Repeat0.eq.Zero _ _)]
  simp [Flatten0.eq.Zero]
  rw [EqCast_0'0.of.Eq (by simp [List.ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength])]

@[path]
private lemma ndarray
  [Zero α]
  {s : List ℕ}
-- given
  (d : Fin s.length) (n : ℕ) :
-- imply
  (0 : NDArray α s).repeat d n = 0 := by
-- proof
  apply congrArg NDArray.mk
  change cast _ (Function.flatten fun j => Function.repeat
    (Function.splitAt (0 : Fin s.prod → α) d j) n) = 0
  have hzero (j : Fin (s.take d).prod) :
    Function.splitAt (0 : Fin s.prod → α) d j = 0 := by
    funext k
    rfl
  simp only [hzero]
  have hrep : Function.repeat (0 : Fin (s.drop d).prod → α) n = 0 := by
    funext k
    simp [Function.repeat, Function.replicate, Function.flatten]
  simp only [hrep]
  have hflat : Function.flatten
    (0 : Fin (s.take d).prod → Fin (n * (s.drop d).prod) → α) = 0 := by
    funext i
    simp [Function.flatten]
  have hcast {m : ℕ} (h : m = (s.set d (n * s[d])).prod) :
    cast (congrArg (fun k => Fin k → α) h) (0 : Fin m → α) = 0 := by
    cases h
    rfl
  change cast _ (Function.flatten
    (0 : Fin (s.take d).prod → Fin (n * (s.drop d).prod) → α)) = 0
  rw [hflat]
  exact hcast (List.ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n).symm


-- created on 2026-09-16
-- updated on 2026-12-13
