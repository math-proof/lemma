module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary.Part3
open MathlibExt.NumberTheory.RothAuxiliary
public section


@[path]
private lemma main
  {n : ℕ}
-- given
  (d : RothMvIndex (n + 1))
  (h : Fin n) :
-- imply
  rothLastTail d h = d h.castSucc := by
-- proof
  simp [rothLastTail, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]


-- created on 2026-10-21
-- updated on 2026-11-29
