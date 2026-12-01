import Def.Data.Vector.Basic
import Def.Function.Type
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
  [AddCommMonoid α]
-- given
  (a : Fin n → α) :
-- imply
  a.sum = a.val.sum := by
-- proof
  rw [Function.sum, finsum_eq_sum_of_fintype]
  simp only [Function.val, List.sum_ofFn]


-- created on 2026-07-22
-- updated on 2026-11-30
