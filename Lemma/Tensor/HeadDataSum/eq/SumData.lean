import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Vector.Sum.of.SEq
import Lemma.Vector.GetCast.eq.Get.of.Eq
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.HeadDataSum.eq.SumData)
- [comm](?lemma=Tensor.SumData.eq.HeadDataSum)
-/
@[path, comm]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α [n]) :
-- imply
  (X.sum 0).data.head = X.data.sum := by
-- proof
  rw [DataSum_0.eq.SumSplitAtData]
  simp
  unfold List.Vector.splitAt
  simp
  erw [Head.eq.Get_0.fin]
  erw [GetSum.eq.SumMapGet.fin]
  apply Sum.of.SEq
  apply SEq.of.All_EqGetS.Eq.fin
  ·
    intro i
    have h_i := i.isLt
    erw [GetMap.eq.UFnGet.fin]
    erw [GetUnflatten.eq.Get_AddMul.fin]
    erw [GetCast.eq.Get.of.Eq.fin (by simp)]
    simp
  ·
    simp

@[path, comm]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (X : NDArray α [n]) :
-- imply
  (X.sum 0).data ⟨0, by simp⟩ = (List.ofFn X.data).sum := by
-- proof
  have hgo : ∀ (k : ℕ) (f : Fin k → α),
      NDArray.sum.go k f = (List.ofFn f).sum := by
    intro k
    induction k with
    | zero => intro f; exact NDArray.sum.go.eq_1 f
    | succ k ih =>
      intro f
      rw [NDArray.sum.go.eq_2, List.ofFn_succ, List.sum_cons, ih]
      congr 2
  rw [NDArray.sum.eq_1]
  rw [dite_eq_left (by simp : 0 < [n].length)]
  if hs : ([n].drop (0 + 1)).prod = 0 then
    simp only [List.drop_succ_cons, List.drop_zero, List.prod_nil] at hs
    omega
  else
    dsimp only
    rw [dite_eq_right hs]
    simp only [List.take_zero, List.prod_nil, List.drop_succ_cons,
      List.drop_zero, List.prod_singleton, Nat.zero_div, Nat.zero_mod,
      Nat.zero_mul, Nat.add_zero, Nat.mul_one, Nat.one_mul]
    rw [hgo]
    apply congrArg List.sum
    apply congrArg List.ofFn
    funext a
    congr 1
    apply Fin.ext
    change 0 / 1 * n + a.val + 0 % 1 = a.val
    norm_num


-- created on 2026-04-24
-- updated on 2026-12-13
