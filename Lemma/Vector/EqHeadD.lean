import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
-- given
  (s : List.Vector α 0)
  (default : α) :
-- imply
  s.headD default = default := by
-- proof
  match s with
  | .nil => rfl

@[path]
private lemma Fun
-- given
  (s : Fin 0 → α)
  (default : α) :
-- imply
  Function.headD s default = default := by
-- proof
  simp [Function.headD]


-- created on 2024-07-01
-- updated on 2026-11-29
