import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
open Tensor Vector


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α [n]) :
-- imply
  X.sum = ⟨[X.data.sum], by simp⟩ := by
-- proof
  let ⟨X⟩ := X
  apply Eq.of.EqDataS
  erw [DataSum_0.eq.SumSplitAtData]
  simp
  ext i
  fin_cases i
  have := GetSum.eq.SumMapGet.fin (X.splitAt 1) ⟨0, by simp⟩
  simp at this
  conv_lhs => simp [this]
  apply congrArg
  ext i
  erw [GetMap.eq.UFnGet.fin]
  erw [GetSplitAt.eq.Get_AddMul_ProdDrop.fin]
  simp

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α [n]) :
-- imply
  X.sum = ⟨fun _ => (List.ofFn X.data).sum⟩ := by
-- proof
  apply congrArg NDArray.mk
  have hgo : ∀ (k : ℕ) (f : Fin k → α),
      NDArray.sum.go k f = (List.ofFn f).sum := by
    intro k
    induction k with
    | zero => intro f; exact NDArray.sum.go.eq_1 f
    | succ k ih =>
      intro f
      rw [NDArray.sum.go.eq_2, List.ofFn_succ, List.sum_cons, ih]
      congr 2
  funext i
  fin_cases i
  change (X.sum 0).data ⟨0, by simp⟩ = (List.ofFn X.data).sum
  rw [NDArray.sum.eq_1]
  rw [dite_eq_left (by simp : 0 < [n].length)]
  if hs : ([n].drop (0 + 1)).prod = 0 then
    simp only [List.drop_succ_cons, List.drop_zero, List.prod_nil] at hs
    omega
  else
    dsimp only
    rw [dite_eq_right hs]
    simp only [List.take_zero, List.prod_nil, List.drop_succ_cons,
      List.drop_zero, List.prod_singleton, Nat.mul_one]
    rw [hgo]
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext a
    congr 1
    apply Fin.ext
    change 0 / 1 * n + a.val + 0 % 1 = a.val
    norm_num


-- created on 2025-10-11
-- updated on 2026-12-14
