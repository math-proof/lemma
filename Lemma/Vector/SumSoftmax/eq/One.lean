import Lemma.Vector.SumDiv.eq.DivSum
import Lemma.Vector.GtSumExp_0
import Def.Function.Function
open Vector Rat


@[path]
private lemma main
  [ExpPos α] [IsOrderedCancelAddMonoid α]
  [NeZero n]
-- given
  (x : List.Vector α n) :
-- imply
  x.softmax.sum = 1 := by
-- proof
  unfold List.Vector.softmax
  simp
  rw [SumDiv.eq.DivSum]
  rw [Div.eq.One.of.Gt_0]
  apply GtSumExp_0

@[path]
private lemma Fun
  [ExpPos α] [IsOrderedCancelAddMonoid α]
  [NeZero n]
-- given
  (x : Fin n → α) :
-- imply
  x.softmax.sum = 1 := by
-- proof
  unfold Function.softmax
  rw [Function.sum, finsum_eq_sum_of_fintype]
  unfold HDiv.hDiv instHDivFintypeFun Exp.exp
  rw [Function.sum, finsum_eq_sum_of_fintype]
  have h_pos : (∑ i : Fin n, Exp.exp (x i)) > 0 :=
    Finset.sum_pos (fun i _ => ExpPos.exp_pos (x i)) Finset.univ_nonempty
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt h_pos)


-- created on 2025-10-07
-- updated on 2026-12-07
