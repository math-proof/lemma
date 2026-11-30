import Def.Data.Vector.Basic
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
  [Mul α] [One α]
-- given
  (a : α)
  (l : Fin n → α) :
-- imply
  (a ::ᵥ l).prodFin = a * l.prodFin := by
-- proof
  simp [Function.prodFin, Function.cons, List.ofFn_succ, List.prod_cons]


-- created on 2026-09-06
-- updated on 2026-11-29
