import Def.LinearAlgebra.Matrix.Permutation
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod


@[path]
private lemma main
  {n : ℕ}
  {w : Fin n → Fin n → ℂ ^ (n × n)}
  {i j : Fin n}
-- given
  (h : ∀ i j, w i j = swapMatrix i j) :
-- imply
  w i j = w j i := by
-- proof
  rw [h i j, h j i, swapMatrix, swapMatrix, Equiv.swap_comm]


-- created on 2020-08-25
-- updated on 2026-12-28
