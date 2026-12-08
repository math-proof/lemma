import Lemma.Vector.EqLogExp
import Lemma.Vector.LogDiv.eq.SubLogS.of.All_Ne_0.Ne_0
import Lemma.Vector.NeSumExp_0
import Lemma.Vector.SoftmaxSub.eq.Softmax
open Vector Log Exp


@[path]
private lemma main
  [NeZero n]
  [LogPos α] [DecidableLT α] [IsOrderedCancelAddMonoid α]
-- given
  (x : List.Vector α n) :
-- imply
  log x.softmax = x - x.max - log (exp (x - x.max)).sum := by
-- proof
  have := SoftmaxSub.eq.Softmax x x.max
  have := congrArg Log.log this
  rw [Softmax.eq.Div_SumExp] at this
  rw [← this]
  rw [LogDiv.eq.SubLogS.of.All_Ne_0.Ne_0]
  ·
    rw [@Vector.EqLogExp]
  ·
    intro i
    rw [GetExp.eq.ExpGet]
    apply Real.NeExp_0
  ·
    apply NeSumExp_0

@[path]
private lemma Fun
  [NeZero n]
  [LogPos α] [DecidableLT α] [IsOrderedCancelAddMonoid α]
-- given
  (x : Fin n → α) :
-- imply
  log x.softmax = x - x.max - log (exp (x - x.max)).sum := by
-- proof
  have := SoftmaxSub.eq.Softmax.fun x x.max
  have := congrArg Log.log this
  simp only [Function.softmax] at this ⊢
  rw [← this]
  rw [LogDiv.eq.SubLogS.of.All_Ne_0.Ne_0.fun]
  ·
    rw [EqLogExp.fun]
  ·
    intro i
    rw [GetExp.eq.ExpGet.fun]
    apply Real.NeExp_0
  ·
    apply NeSumExp_0.fun


-- created on 2025-11-30
-- updated on 2026-12-08
