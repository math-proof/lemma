import Lemma.Tensor.EqGet0_0
import Lemma.Tensor.GetAdd.eq.AddGetS.of.GtLength_0
import Lemma.Tensor.UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0
open Tensor


@[path]
private lemma main
  [AddMonoid α]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : Fin n → Tensor α s)
  (k : Fin s[0]) :
-- imply
  (∑ i < n, X[i]).get ⟨k, by apply GtLength.of.GtLength_0 h_s⟩ = ∑ i < n, X[i].get ⟨k, by apply GtLength.of.GtLength_0 h_s⟩ := by
-- proof
  let f := fun X : Tensor α s => X.get ⟨k, by apply GtLength.of.GtLength_0 h_s⟩
  have h_f0 : f 0 = 0 := by
    apply EqGet0_0.fin
  have h_add : ∀ a b : Tensor α s, f (a + b) = f a + f b := by
    intro a b
    simp [f]
    apply GetAdd.eq.AddGetS.of.GtLength_0 h_s
  have := UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0.fin h_f0 h_add X
  simp [f] at this
  assumption

@[path]
private lemma ndarray
  [AddMonoid α]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : Fin n → NDArray α s)
  (k : Fin s[0]) :
-- imply
  (([i : n] X[i]).sum 0).get ⟨k, by apply GtLength.of.GtLength_0.ndarray h_s⟩ = ([i : n] X[i].get ⟨k, by apply GtLength.of.GtLength_0.ndarray h_s⟩).sum 0 := by
-- proof
  let f := fun X : NDArray α s => X.get ⟨k, by apply GtLength.of.GtLength_0.ndarray h_s⟩
  have h_f0 : f 0 = 0 := by
    cases s with
    | nil => simp at h_s
    | cons n s => rfl
  have h_add : ∀ a b : NDArray α s, f (a + b) = f a + f b := by
    intro a b
    simp [f]
    apply GetAdd.eq.AddGetS.of.GtLength_0.ndarray h_s
  have := UFnSumStack.eq.SumStack_UFn.All_EqUFnAdd.EqUFn_0.ndarray_fin h_f0 h_add X
  simp [f] at this
  assumption


-- created on 2026-07-22
-- updated on 2026-12-24
