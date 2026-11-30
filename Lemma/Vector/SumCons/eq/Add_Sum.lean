import Def.Data.Vector.Basic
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
  [Add α] [Zero α]
-- given
  (a : α)
  (l : Fin n → α) :
-- imply
  (a ::ᵥ l).sumFin = a + l.sumFin := by
-- proof
  simp [Function.sumFin, Function.cons, List.ofFn_succ, List.sum_cons]


-- created on 2025-10-03
-- updated on 2026-11-29
