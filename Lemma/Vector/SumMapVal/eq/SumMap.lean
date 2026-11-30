import Def.Data.Vector.Basic
import Theorem.Data.Vector.Basic


@[path]
private lemma main
  [Add β] [Zero β]
  {s : List.Vector α n}
  {f : α → β} :
-- imply
  (s.val.map f).sum = (s.map f).sum :=
-- proof
  rfl

@[path]
private lemma Fun
  [Add β] [Zero β]
  {s : Fin n → α}
  {f : α → β} :
-- imply
  (s.val.map f).sum = (s.map f).sumFin := by
-- proof
  simp only [Function.sumFin, Function.val]
  rw [List.map_ofFn]
  rfl


-- created on 2024-07-01
-- updated on 2026-11-29
