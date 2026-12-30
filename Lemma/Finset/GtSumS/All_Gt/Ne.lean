import Lemma.Finset.Any.All.Ne
import Lemma.Finset.GtSumS.Any_Gt.All_Ge
import Lemma.Finset.All_Ge.All_Gt
open Finset


@[path]
private lemma main
  [AddCommMonoid N] [PartialOrder N] [IsOrderedCancelAddMonoid N]
  {s : Finset ι}
  {x y : ι → N}
-- given
  (h_s : s ≠ ∅)
  (h : ∀ i ∈ s, x i > y i) :
-- imply
  ∑ i ∈ s, (x i) > ∑ i ∈ s, (y i) :=
-- proof
  GtSumS.Any_Gt.All_Ge (All_Ge.All_Gt h) (Any.All.Ne h_s h)


-- created on 2025-10-08
