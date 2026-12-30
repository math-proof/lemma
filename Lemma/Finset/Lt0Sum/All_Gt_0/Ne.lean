import Lemma.Finset.GtSumS.All_Gt.Ne
open Finset


@[path]
private lemma main
  [AddCommMonoid N] [PartialOrder N] [IsOrderedCancelAddMonoid N]
  {s : Finset ι}
  {x : ι → N}
-- given
  (h_s : s ≠ ∅)
  (h : ∀ i ∈ s, x i > 0) :
-- imply
  0 < ∑ i ∈ s, x i := by
-- proof
  have := GtSumS.All_Gt.Ne (x := x) (y := fun _ => 0) h_s h
  simp_all


-- created on 2025-10-08
-- updated on 2026-12-30
