import Lemma.Finset.All_EqCastCongrArg_NeEmptyAllSEqOf.All_Simeq.Ne
import Lemma.Finset.Sum.of.All_Eq
import Lemma.Vector.Sum.as.Sum_Cast.of.Eq
import Instance.HEqual.FunctionFin.FunctionFin
open Finset Vector


@[path]
private lemma main
  [AddCommMonoid α]
  [DecidableEq ι]
  {s : Finset ι}
  {x : ι → List.Vector α n}
  {y : ι → List.Vector α n'}
-- given
  (h_s : s ≠ ∅)
  (h : ∀ i ∈ s, x i ≃ y i) :
-- imply
  ∑ i ∈ s, x i ≃ ∑ i ∈ s, y i := by
-- proof
  let ⟨i, hi⟩ := Any_In.of.Ne_Empty h_s
  have hi := h i hi
  have h := All_EqCastCongrArg_NeEmptyAllSEqOf.All_Simeq.Ne h_s h
  have h := Sum.of.All_Eq h
  rw [← h]
  apply Sum.as.Sum_Cast.of.Eq hi.left

@[path]
private lemma Fun
  [AddCommMonoid α]
  [DecidableEq ι]
  {s : Finset ι}
  {x : ι → Fin n → α}
  {y : ι → Fin n' → α}
-- given
  (h_s : s ≠ ∅)
  (h : ∀ i ∈ s, (x i) ＝ (y i)) :
-- imply
  ∑ i ∈ s, x i ＝ ∑ i ∈ s, y i := by
-- proof
  let ⟨i, hi⟩ := Any_In.of.Ne_Empty h_s
  have hi := h i hi
  have h := All_EqCastCongrArg_NeEmptyAllSEqOf.All_Simeq.Ne (Vector := fun k => Fin k → α) h_s h
  have h := Sum.of.All_Eq h
  rw [← h]
  apply Sum.as.Sum_Cast.of.Eq.fun hi.left


-- created on 2025-11-06
-- updated on 2026-12-07
