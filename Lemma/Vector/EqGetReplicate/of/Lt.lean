import Def.Data.Vector.Basic
import Initialize.Tactic.Attr.Basic
import Instance.Data.Fin.Fun


@[path]
private lemma main
-- given
  (h : i < n) :
-- imply
  (List.Vector.replicate n a)[i] = a := by
-- proof
  simp [GetElem.getElem]

@[path]
private lemma Fun
-- given
  (h : i < n) :
-- imply
  (Function.replicate n a)[i] = a := by
-- proof
  simp [Function.replicate]


-- created on 2025-07-06
-- updated on 2026-11-29
