import Lemma.Tensor.EqGetStack
import Lemma.Tensor.Sum_0.eq.Sum_Get
import Lemma.Tensor.EqStack_0'0
import Lemma.Tensor.EqSum0_0
import Lemma.Tensor.SEqAddS.of.SEq.SEq
import Lemma.Tensor.SumStack.of.All_Eq
import Lemma.Tensor.Sum_Add.eq.AddSumS
open Bool Tensor
set_option maxHeartbeats 500000


@[path]
private lemma Comm
  [AddCommMonoid α]
-- given
  (f : Fin m → Fin n → Tensor α s) :
-- imply
  ∑ i < m, ∑ j < n, f i j = ∑ j < n, ∑ i < m, f i j := by
-- proof
  induction m generalizing n s with
  | zero =>
    apply Eq.trans (Sum.eq.Zero _)
    symm
    apply (SumStack.of.All_Eq
      (X := fun j => (∑ i < 0, f i j : Tensor α s))
      (Y := fun _ => (0 : Tensor α s))
      (fun _ => Sum.eq.Zero _)).trans
    erw [EqStack_0'0 s n, EqSum0_0 (n :: s) 0]
    rfl
  | succ m ih =>
    erw [SumStack.eq.AddSumSStack.fin (fun i : Fin (m + 1) => ∑ j < n, f i j)]
    rw [ih]
    have h_all : ∀ j : Fin n, (∑ i < m + 1, f i j : Tensor α s) =
      let lhs : Tensor α s := ∑ i < m, f ⟨i, by grind⟩ j
      let rhs : Tensor α s := ∑ i < 1, f ⟨m, by grind⟩ j
      lhs + rhs := by
      intro j
      simp [SumStack.eq.AddSumSStack.fin (fun i : Fin (m + 1) => f i j)]
    have h_sum := SumStack.of.All_Eq
      (X := fun j => (∑ i < m + 1, f i j : Tensor α s))
      (Y := fun j =>
        let lhs : Tensor α s := ∑ i < m, f ⟨i, by grind⟩ j
        let rhs : Tensor α s := ∑ i < 1, f ⟨m, by grind⟩ j
        lhs + rhs) h_all
    symm
    apply h_sum.trans
    conv_lhs => erw [Sum_Add.eq.AddSumS]
    apply Eq.of.SEq
    apply SEqAddS.of.SEq.SEq
    ·
      rfl
    ·
      erw [EqSumStack.fn]
      simp
      have h_all : ∀ i : Fin n, (∑ j < 1, f ⟨m, by grind⟩ i : Tensor α s) = f ⟨m, by grind⟩ i := by
        intro i
        erw [EqSumStack]
      have h_sum := SumStack.of.All_Eq
        (X := fun i => (∑ j < 1, f ⟨m, by grind⟩ i : Tensor α s))
        (Y := fun i => f ⟨m, by grind⟩ i) h_all
      apply SEq.of.Eq
      apply h_sum.trans
      rfl

@[path]
private lemma ndarray_Comm
  [AddCommMonoid α]
-- given
  (f : Fin m → Fin n → NDArray α s) :
-- imply
  ([i : m] ([j : n] f i j).sum 0).sum 0 =
    ([j : n] ([i : m] f i j).sum 0).sum 0 := by
-- proof
  have sum_stack {k : ℕ} (g : Fin k → NDArray α s) :
    ([i : k] g[i]).sum 0 = ∑ i : Fin k, g[i] := by
    rw [Sum_0.eq.Sum_Get.ndarray]
    apply Finset.sum_congr rfl
    intro i _
    exact EqGetStack.ndarray g i
  simp only [GetElem.getElem] at sum_stack
  refine (sum_stack (fun i => ([j : n] f i j).sum 0)).trans ?_
  refine Eq.trans ?_ (sum_stack (fun j => ([i : m] f i j).sum 0)).symm
  refine Eq.trans ?_ ((Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := f)).trans ?_)
  ·
    apply Finset.sum_congr rfl
    intro i _
    exact sum_stack (f i)
  ·
    apply Finset.sum_congr rfl
    intro j _
    exact (sum_stack (fun i => f i j)).symm


-- created on 2026-07-23
-- updated on 2026-12-29
