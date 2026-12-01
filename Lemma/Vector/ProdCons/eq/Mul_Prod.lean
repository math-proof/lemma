import Def.Data.Vector.Basic
import Def.Function.Type
import Notation.Data.Vector.Cons
import Instance.Data.Vector.Vector


@[path]
private lemma main
  [Mul α] [One α]
-- given
  (a : α)
  (l : List.Vector α n) :
-- imply
  (a ::ᵥ l).prod = a * l.prod := by
-- proof
  obtain ⟨l, hl⟩ := l
  unfold List.Vector.prod
  simp

@[path]
private lemma Fun
  [CommMonoid α]
-- given
  (a : α)
  (l : Fin n → α) :
-- imply
  (a ::ᵥ l).finprod = a * l.finprod := by
-- proof
  rw [Function.finprod, Function.finprod, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype]
  rw [Fin.prod_univ_succ]
  simp [Function.cons]


-- created on 2026-09-06
-- updated on 2026-11-30
