import Def.Data.Vector.Basic
import Def.Function.Type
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
  [AddCommMonoid β]
  {s : Fin n → α}
  {f : α → β} :
-- imply
  (s.val.map f).sum = (s.map f).sum := by
-- proof
  rw [Function.sum, finsum_eq_sum_of_fintype]
  simp only [Function.val, Function.map]
  rw [List.map_ofFn, List.sum_ofFn]
  rfl


-- created on 2024-07-01
-- updated on 2026-11-30
