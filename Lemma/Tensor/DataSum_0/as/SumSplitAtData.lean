import Lemma.Bool.SEq.is.SEqCast.of.Eq
import Lemma.Tensor.DataSum_0.eq.SumSplitAtData
import Lemma.Vector.HeadMap.eq.UFnHead
import Def.Data.Tensor.Sum
open Bool Tensor Vector


@[path, comm, cast]
private lemma main
  [Add α] [Zero α]
-- given
  (X : Tensor α s) :
-- imply
  (X.sum 0).data ≃ (X.data.splitAt 1).sum := by
-- proof
  match s with
  | .nil =>
    unfold Tensor.sum
    simp
    apply SEqCast.of.SEq.Eq (by simp)
    apply SEq.of.All_EqGetS.Eq.fin
    ·
      intro t
      have h_t := t.isLt
      conv_rhs at h_t => simp
      fin_cases t
      simp
      erw [GetFlatten.eq.Get.of.Eq_AddMul.fin (i := ⟨0, by grind⟩) (j := ⟨0, by grind⟩) (by grind)]
      simp
      congr
      erw [HeadMap.eq.UFnHead]
      erw [EqHeadSplitAt_0]
      rfl
    ·
      simp
  | s₀ :: s =>
    rw [DataSum_0.eq.SumSplitAtData]
    rfl

@[path]
private lemma ndarray
  [Add α] [Zero α]
  (X : NDArray α s) :
  Function.SEq (X.sum 0).data
    (List.ofFn (Function.splitAt X.data 1)).sum := by
  have hgo : ∀ (k : ℕ) (f : Fin k → α),
      NDArray.sum.go k f = (List.ofFn f).sum := by
    intro k
    induction k with
    | zero => intro f; exact NDArray.sum.go.eq_1 f
    | succ k ih =>
      intro f
      rw [NDArray.sum.go.eq_2, List.ofFn_succ, List.sum_cons, ih]
      congr 2 <;> funext i <;> exact congrArg f (Fin.ext rfl)
  cases s with
  | nil =>
    refine ⟨by simp, ?_⟩
    apply heq_of_eq
    funext i
    fin_cases i
    simp [NDArray.sum, hgo]
  | cons n s =>
    simp only [NDArray.sum, List.length_cons, Nat.zero_lt_succ, dite_eq_left,
      List.take_zero, List.take_cons, List.prod_cons, List.drop_one]
    by_cases hs : s.prod = 0
    · refine ⟨by simp, ?_⟩
      apply heq_of_eq
      funext i
      exact Fin.elim0 (hs ▸ i)
    · refine ⟨by simp, ?_⟩
      apply heq_of_eq
      funext i
      simp only [hs, dite_eq_right hs]
      rw [hgo]
      have hsum_apply {m : ℕ} (rows : List (Fin m → α)) (j : Fin m) :
          rows.sum j = (rows.map (· j)).sum := by
        induction rows with
        | nil => rfl
        | cons row rows ih => simp only [List.sum_cons, Pi.add_apply, List.map_cons, List.sum_cons, ih]
      rw [hsum_apply]
      simp only [List.ofFn_map, List.map_map, Function.comp_def]
      congr 1
      funext a
      congr 1
      apply Fin.ext
      simp [Function.splitAt, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm]


-- created on 2026-07-22