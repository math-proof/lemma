module
public import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
public import Initialize.Tactic.Attr.Basic
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary


@[path]
private lemma main
  {m : ℕ}
-- given
  (r : Fin m → ℕ) (i : RothMvIndex m) (h : Fin m) :
-- imply
  rothRidoutComplement r i h = r[h.1]'h.isLt - i h := by
-- proof
  simp [rothRidoutComplement]
  rfl


-- created on 2026-10-21
-- updated on 2026-12-21
