import Instance.Coe.FunctionFin.FunctionFin
import Def.FunctionFin.FunctionFin.Function
import Initialize.Tactic.Attr.Basic
import Instance.Data.Vector.Basic.Arithmetic


@[path]
private lemma main
  [Coe α β]
-- given
  (v : List.Vector α n) :
-- imply
  (v : List.Vector β n) = v.map Coe.coe := by
-- proof
  rfl

@[path]
private lemma Fun
  [Coe α β]
-- given
  (v : Fin n → α) :
-- imply
  (v : Fin n → β) = v.map Coe.coe := by
-- proof
  rfl


-- created on 2026-07-28
-- updated on 2026-11-29
