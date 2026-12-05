import Lemma.Real.NeExp_0
import Lemma.Vector.GetDiv.eq.DivGet
import Lemma.Vector.ExpAdd.eq.MulExpS
import Lemma.Vector.Softmax.eq.Div_SumExp
import Lemma.Vector.SumMul.eq.MulSum
open Rat Real Vector


@[path]
private lemma main
  [ExpRing α]
-- given
  (x : List.Vector α n)
  (δ : α) :
-- imply
  (x + δ).softmax = x.softmax := by
-- proof
  simp [Softmax.eq.Div_SumExp]
  rw [ExpAdd.eq.MulExpS.scalar]
  rw [SumMul.eq.MulSum]
  ext i
  repeat rw [GetDiv.eq.DivGet.fin]
  rw [GetMul.eq.MulGet.fin]
  rw [DivMulS.eq.Div.of.Ne_0]
  apply Real.NeExp_0

@[path]
private lemma Fun
  [ExpRing α]
-- given
  (x : Fin n → α)
  (δ : α) :
-- imply
  (x + δ).softmax = x.softmax := by
-- proof
  funext i
  unfold Function.softmax
  change Exp.exp (x[i] + δ) / (∑ j : Fin n, Exp.exp (x[j] + δ)) =
    Exp.exp x[i] / ∑ j : Fin n, Exp.exp x[j]
  rw [Real.ExpAdd.eq.MulExpS]
  have h_sum : ∑ j : Fin n, Exp.exp (x[j] + δ) = (∑ j : Fin n, Exp.exp x[j]) * Exp.exp δ := by
    simp_rw [Real.ExpAdd.eq.MulExpS]
    rw [Finset.sum_mul]
  rw [h_sum]
  apply DivMulS.eq.Div.of.Ne_0
  apply Real.NeExp_0


-- created on 2025-11-30
-- updated on 2026-12-05
