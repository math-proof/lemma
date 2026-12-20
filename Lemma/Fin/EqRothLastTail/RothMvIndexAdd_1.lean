module
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary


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
-- updated on 2026-12-20
