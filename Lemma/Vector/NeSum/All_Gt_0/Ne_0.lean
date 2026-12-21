import Lemma.Vector.GtSum.All_Gt_0.Gt_0
import Lemma.Nat.Ne.of.Gt
open Fin Nat Vector


@[path]
private lemma main
  [AddCommMonoid N] [PartialOrder N] [IsOrderedCancelAddMonoid N]
  {x : Fin n → N}
-- given
  (h_n : n ≠ 0)
  (h : ∀ i : Fin n, x[i] > 0) :
-- imply
  ∑ i : Fin n, x[i] ≠ 0 := by
-- proof
  apply Ne.of.Gt
  exact GtSum.All_Gt_0.Gt_0 (Nat.pos_of_ne_zero h_n) h


-- created on 2025-12-04
-- updated on 2026-12-21
