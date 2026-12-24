import Lemma.Finset.All_EqCastCongrArg_NeEmptyAllSEqOf.All_Simeq.Ne
import Lemma.Finset.Sum.of.All_Eq
import Lemma.Tensor.Sum.as.Sum_Cast.of.Eq
open Finset Tensor


@[path]
private lemma main
  [AddCommMonoid α]
  [DecidableEq ι]
  {S : Finset ι}
  {X : ι → Tensor α s}
  {Y : ι → Tensor α s'}
-- given
  (h_s : S ≠ ∅)
  (h : ∀ i ∈ S, X i ≃ Y i) :
-- imply
  ∑ i ∈ S, X i ≃ ∑ i ∈ S, Y i := by
-- proof
  let ⟨i, hi⟩ := Any_In.of.Ne_Empty h_s
  have hi := h i hi
  have h := All_EqCastCongrArg_NeEmptyAllSEqOf.All_Simeq.Ne h_s h
  have h := Sum.of.All_Eq h
  rw [← h]
  apply Sum.as.Sum_Cast.of.Eq hi.left

@[path]
private lemma ndarray
  [AddCommMonoid α]
  [DecidableEq ι]
  {S : Finset ι}
  {X : ι → NDArray α s}
  {Y : ι → NDArray α s'}
-- given
  (h_s : S ≠ ∅)
  (h : ∀ i ∈ S, X i ≃ Y i) :
-- imply
  ∑ i ∈ S, X i ≃ ∑ i ∈ S, Y i := by
-- proof
  let ⟨i, hi⟩ := Any_In.of.Ne_Empty h_s
  have hi := h i hi
  have h := All_EqCastCongrArg_NeEmptyAllSEqOf.All_Simeq.Ne h_s h
  have h := Sum.of.All_Eq h
  rw [← h]
  apply Sum.as.Sum_Cast.of.Eq.ndarray hi.left


-- created on 2025-11-06
-- updated on 2026-12-24
