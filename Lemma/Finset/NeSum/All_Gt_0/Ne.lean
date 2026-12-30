import Lemma.Finset.Lt0Sum.All_Gt_0.Ne
import Lemma.Nat.Ne.of.Gt
open Finset Nat


@[path]
private lemma main
  [AddCommMonoid N] [PartialOrder N] [IsOrderedCancelAddMonoid N]
  {s : Finset ι}
  {x : ι → N}
-- given
  (h₀ : s ≠ ∅)
  (h₁ : ∀ i ∈ s, x i > 0) :
-- imply
  ∑ i ∈ s, (x i) ≠ 0 := by
-- proof
  apply Ne.of.Gt
  apply Lt0Sum.All_Gt_0.Ne h₀ h₁


-- created on 2025-12-04
-- updated on 2026-12-30
