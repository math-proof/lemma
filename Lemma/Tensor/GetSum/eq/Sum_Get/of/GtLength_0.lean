import Lemma.Finset.UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0
import Lemma.Tensor.EqGet0_0
import Lemma.Tensor.GetAdd.eq.AddGetS.of.GtLength_0
open Finset Tensor


@[path]
private lemma main
  [AddCommMonoid α]
  [DecidableEq ι]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : ι → Tensor α s)
  (k : Fin s[0])
  (S : Finset ι) :
-- imply
  (∑ i ∈ S, X i).get ⟨k, by apply GtLength.of.GtLength_0 h_s⟩ = ∑ i ∈ S, (X i).get ⟨k, by apply GtLength.of.GtLength_0 h_s⟩ := by
-- proof
  let f := fun X : Tensor α s => X.get ⟨k, by apply GtLength.of.GtLength_0 h_s⟩
  have h_f0 : f 0 = 0 := by
    apply EqGet0_0.fin
  have h_add : ∀ (a b : Tensor α s), f (a + b) = f a + f b := by
    intro a b
    simp [f]
    apply GetAdd.eq.AddGetS.of.GtLength_0 h_s
  have := UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0 h_f0 h_add S X
  simp [f] at this
  assumption

@[path]
private lemma ndarray
  [AddCommMonoid α]
  [DecidableEq ι]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : ι → NDArray α s)
  (k : Fin s[0])
  (S : Finset ι) :
-- imply
  (∑ i ∈ S, X i).get ⟨k, by apply GtLength.of.GtLength_0.ndarray h_s⟩ = ∑ i ∈ S, (X i).get ⟨k, by apply GtLength.of.GtLength_0.ndarray h_s⟩ := by
-- proof
  let f := fun X : NDArray α s => X.get ⟨k, by apply GtLength.of.GtLength_0.ndarray h_s⟩
  have h_f0 : f 0 = 0 := by
    cases s with
    | nil => simp at h_s
    | cons n s => rfl
  have h_add : ∀ a b : NDArray α s, f (a + b) = f a + f b := by
    intro a b
    cases s with
    | nil => simp at h_s
    | cons n s => rfl
  have := UFnSum.eq.Sum_UFn.All_EqUFnAdd.EqUFn_0 h_f0 h_add S X
  simp [f] at this
  assumption

@[path]
private lemma fin
  [AddCommMonoid α]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : Fin n → Tensor α s)
  (k : Fin s[0]) :
-- imply
  (∑ i : Fin n, X i).get ⟨k, by apply GtLength.of.GtLength_0 h_s⟩ = ∑ i : Fin n, (X i).get ⟨k, by apply GtLength.of.GtLength_0 h_s⟩ :=
-- proof
  main h_s X k (Finset.univ : Finset (Fin n))

@[path]
private lemma ndarray_fin
  [AddCommMonoid α]
  {s : List ℕ}
-- given
  (h_s : s.length > 0)
  (X : Fin n → NDArray α s)
  (k : Fin s[0]) :
-- imply
  (∑ i : Fin n, X[i]).get ⟨k, by apply GtLength.of.GtLength_0.ndarray h_s⟩ = ∑ i : Fin n, X[i].get ⟨k, by apply GtLength.of.GtLength_0.ndarray h_s⟩ :=
-- proof
  ndarray h_s X k (Finset.univ : Finset (Fin n))


-- created on 2025-11-06
-- updated on 2026-12-22
