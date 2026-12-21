module
public import Lemma.Fin.EqRothMvOrder_Single
open MathlibExt.NumberTheory.RothAuxiliary Fin


@[path]
private lemma main
  {m : ℕ}
-- given
  (i : RothMvIndex m) (h : Fin m) :
-- imply
  rothMvOrder (i + Finsupp.single h 1) = rothMvOrder i + 1 := by
-- proof
  have rothMvOrder_add (i j : RothMvIndex m) :
    rothMvOrder (i + j) = rothMvOrder i + rothMvOrder j := by
    simp [rothMvOrder, Finset.sum_add_distrib]
  rw [rothMvOrder_add, EqRothMvOrder_Single]


-- created on 2026-10-21
-- updated on 2026-11-29
