import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (a : List.Vector α n) :
-- imply
  a.sum = a.val.sum := by
-- proof
  rfl

@[path]
private lemma Fun
  [Add α] [Zero α]
-- given
  (a : Fin n → α) :
-- imply
  a.sumFin = a.val.sum :=
-- proof
  rfl


-- created on 2026-07-22
-- updated on 2026-11-29
