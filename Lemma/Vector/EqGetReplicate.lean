import Def.Data.Vector.Basic
import Initialize.Tactic.Attr.Basic
import Instance.Data.Fin.Fun


@[path]
private lemma main
-- given
  (i: Fin n) :
-- imply
  (List.Vector.replicate n a).get i = a := by
-- proof
  simp

@[path]
private lemma Fun
-- given
  (i : Fin n) :
-- imply
  (Function.replicate n a)[i] = a := by
-- proof
  simp [Function.replicate]


-- created on 2025-09-23
-- updated on 2026-11-29
