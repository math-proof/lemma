import Def.Data.Vector.Basic
import Def.Function.Type
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector
import Lemma.List.Sum.eq.SumFinLength_Get
open List


/--
attribute generated:
- [path](?lemma=Vector.Sum.eq.Sum_Get)
- [fin](?lemma=Vector.Sum.eq.Sum_Get)
-/
@[path, fin]
private lemma main
  [AddCommMonoid α]
-- given
  (v : List.Vector α n) :
-- imply
  v.sum = ∑ i : Fin n, v[i] := by
-- proof
  obtain ⟨v, h⟩ := v
  unfold List.Vector.sum
  simp
  rw [Sum.eq.SumFinLength_Get v]
  congr
  aesop

@[path, Fun]
private lemma Fun
  [AddCommMonoid α]
-- given
  (v : Fin n → α) :
-- imply
  v.sum = ∑ i : Fin n, v[i] := by
-- proof
  simp [Function.sum, finsum_eq_sum_of_fintype]


-- created on 2019-11-10
-- updated on 2026-11-30
