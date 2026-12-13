import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.DataRepeat.as.FlattenMapSplitAtData
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetFlatten.eq.Get.of.Eq_AddMul
import Lemma.Vector.GetRepeat.eq.Get_Mod
import Lemma.Vector.SEq.of.All_EqGetS.Eq
import Lemma.Vector.SplitAtExp.eq.ExpSplitAt
open Bool Exp Fin List Tensor Vector


@[path]
private lemma main
  [Exp α]
-- given
  (X : Tensor α s)
  (n : ℕ)
  (d : Fin s.length) :
-- imply
  (exp X).repeat d n = exp (X.repeat d n) := by
-- proof
  apply Eq.of.EqDataS
  rw [DataExp.eq.ExpData]
  simp [DataRepeat.eq.Cast_FlattenMapSplitAtData]
  have h_prod := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n
  symm at h_prod
  apply EqCast.of.SEq.Eq h_prod
  rw [DataExp.eq.ExpData]
  rw [SplitAtExp.eq.ExpSplitAt]
  apply SEq.of.All_EqGetS.Eq.fin h_prod
  intro t
  have h_t := t.isLt
  rw [GetExp.eq.ExpGet.fin]
  let ⟨q, r, h_qr⟩ := Any_Eq_AddMul.of.Lt_Mul h_t
  rw [GetCast.eq.Get.of.Eq.fin h_prod ]
  simp [GetFlatten.eq.Get.of.Eq_AddMul.fin h_qr]
  simp [GetRepeat.eq.Get_Mod.fin]
  simp [GetExp.eq.ExpGet.fin]

@[path]
private lemma ndarray
  [Exp α]
-- given
  (X : NDArray α s)
  (n : ℕ)
  (d : Fin s.length) :
-- imply
  (exp X).repeat d n = exp (X.repeat d n) := by
-- proof
  apply congrArg NDArray.mk
  let rows := Function.splitAt X.data d
  have hprod := ProdSet__Mul_Get.eq.MulProd_Mul_Prod.of.GtLength d.isLt n
  have hrep (v : Fin (s.drop d).prod → α) :
    Function.repeat (Exp.exp v) n = Exp.exp (Function.repeat v n) := by
    funext i
    simp only [Function.repeat, Function.replicate, Function.flatten]
    rfl
  have hflat {a b : ℕ} (M : Fin a → Fin b → α) :
    Exp.exp (Function.flatten M) = Function.flatten (fun i => Exp.exp (M i)) := by
    funext i
    rfl
  have hcast {m p : ℕ} (h : m = p) (v : Fin m → α) :
    Exp.exp (cast (congrArg (fun k => Fin k → α) h) v) =
      cast (congrArg (fun k => Fin k → α) h) (Exp.exp v) := by
    cases h
    rfl
  change cast (congrArg (fun k => Fin k → α) hprod.symm)
      (Function.flatten (fun i => Function.repeat (Exp.exp (rows i)) n)) =
    Exp.exp (cast (congrArg (fun k => Fin k → α) hprod.symm)
      (Function.flatten (fun i => Function.repeat (rows i) n)))
  rw [hcast, hflat]
  have hrows : (fun i => Function.repeat (Exp.exp (rows i)) n) =
      (fun i => Exp.exp (Function.repeat (rows i) n)) := by
    funext i
    exact hrep (rows i)
  simp only [hrows]
  exact hprod.symm


-- created on 2025-12-04
-- updated on 2026-12-13
