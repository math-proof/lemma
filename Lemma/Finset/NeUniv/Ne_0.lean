import Lemma.Finset.NeUniv.Gt_0
open Finset


@[path]
private lemma main
-- given
  (h : n ≠ 0) :
-- imply
  (Finset.univ : Finset (Fin n)) ≠ ∅ := by
-- proof
  apply NeUniv.Gt_0
  omega


-- created on 2025-12-04
