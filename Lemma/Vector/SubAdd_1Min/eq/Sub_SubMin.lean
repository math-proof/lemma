import Def.Function.Function
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
-- given
  (v : Fin n → ℤ) :
-- imply
  v + 1 - ((l ⊓ n : ℕ) : ℤ) = v - ((l ⊓ n - 1 : ℕ) : ℤ) := by
-- proof
  funext i
  change v[i] + 1 - ((l ⊓ n : ℕ) : ℤ) = v[i] - ((l ⊓ n - 1 : ℕ) : ℤ)
  have := NeZero.pos l
  have := NeZero.pos n
  omega


-- created on 2026-12-23
