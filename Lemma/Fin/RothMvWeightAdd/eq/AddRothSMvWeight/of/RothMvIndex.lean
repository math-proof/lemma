module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {m : ℕ}
  (r : Fin m → ℕ) (i j : RothMvIndex m) :
-- imply
  rothMvWeight r (i + j) = rothMvWeight r i + rothMvWeight r j := by
-- proof
  simp only [rothMvWeight, Finsupp.add_apply, Nat.cast_add, add_div,
    Finset.sum_add_distrib]


-- created on 2026-10-21
-- updated on 2026-11-29
