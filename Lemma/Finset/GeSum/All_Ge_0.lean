import Lemma.Finset.GeSumS.of.All_Ge
open Finset


@[path]
private lemma main
  [AddCommMonoid N] [PartialOrder N] [IsOrderedAddMonoid N]
  {s : Finset ι}
  {x : ι → N}
-- given
  (h : ∀ i ∈ s, x i ≥ 0) :
-- imply
  ∑ i ∈ s, (x i) ≥ 0 := by
-- proof
  have := GeSumS.of.All_Ge (x := x) (y := fun _ => 0) h
  simp_all


-- created on 2025-04-06
-- updated on 2026-12-30
