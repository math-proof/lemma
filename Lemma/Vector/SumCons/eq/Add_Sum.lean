import Def.Data.Vector.Basic
import Def.Function.Type
import Notation.Data.Vector.Cons
import Instance.Data.Vector.Vector
import Lemma.List.SumCons.eq.Add_Sum
open List


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (a : α)
  (l : List.Vector α n) :
-- imply
  (a ::ᵥ l).sum = a + l.sum :=
-- proof
  SumCons.eq.Add_Sum

@[path]
private lemma Fun
  [AddCommMonoid α]
-- given
  (a : α)
  (l : Fin n → α) :
-- imply
  (a ::ᵥ l).sum = a + l.sum := by
-- proof
  rw [Function.sum, Function.sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rw [Fin.sum_univ_succ]
  simp [Function.cons]


-- created on 2025-10-03
-- updated on 2026-11-30
