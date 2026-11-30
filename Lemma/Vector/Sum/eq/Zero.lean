import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (s : List.Vector α 0) :
-- imply
  s.sum = 0 := by
-- proof
  match s with
  | ⟨v, property⟩ =>
    simp at property
    simp [List.Vector.sum, property]

@[path]
private lemma Fun
  [Add α] [Zero α]
-- given
  (s : Fin 0 → α) :
-- imply
  s.sumFin = 0 := by
-- proof
  simp [Function.sumFin]


-- created on 2024-07-01
-- updated on 2026-11-29
