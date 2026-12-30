import Lemma.Tensor.EqGetStack
import Lemma.Tensor.Sum_0.eq.Sum_Get
import Lemma.Tensor.EqSumStack
import Lemma.Tensor.SumStack.eq.AddSumSStack
open Nat Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum_Add.eq.AddSumS)
- [comm](?lemma=Tensor.AddSumS.eq.Sum_Add)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
-- given
  (A B : Fin n → Tensor α s) :
-- imply
  ∑ i < n, (A i + B i) = ∑ i < n, A i + ∑ i < n, B i := by
-- proof
  induction n generalizing s with
  | zero =>
    rw [Sum.eq.Zero]
    conv_rhs => rw [Sum.eq.Zero]
    conv_rhs =>
      arg 2
      rw [Sum.eq.Zero]
    grind
  | succ n ih =>
    have := SumStack.eq.AddSumSStack.fin (fun i : Fin (n + 1) => A i + B i)
    apply this.trans
    erw [ih]
    have := SumStack.eq.AddSumSStack.fin (fun i : Fin (n + 1) => A i)
    simp at this
    rw [this]
    have := SumStack.eq.AddSumSStack.fin (fun i : Fin (n + 1) => B i)
    simp at this
    rw [this]
    erw [Add_Add.eq.AddAdd]
    conv_rhs =>
      arg 1
      erw [AddAdd.comm]
    conv_rhs => erw [AddAdd.eq.Add_Add]
    congr 1
    repeat rw [EqSumStack.fn]
    rfl

@[path, comm]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (A B : Fin n → NDArray α s) :
-- imply
  ([i : n] (A[i] + B[i])).sum 0 = ([i : n] A[i]).sum 0 + ([i : n] B[i]).sum 0 := by
-- proof
  rw [Sum_0.eq.Sum_Get.ndarray, Sum_0.eq.Sum_Get.ndarray, Sum_0.eq.Sum_Get.ndarray]
  erw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  erw [EqGetStack.ndarray A i, EqGetStack.ndarray B i]
  exact EqGetStack.ndarray (fun j => A[j] + B[j]) i


-- created on 2026-07-23
-- updated on 2026-12-29
