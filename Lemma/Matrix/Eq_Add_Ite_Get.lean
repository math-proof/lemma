import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Instance.SMul.Function.Matrix
import Syntax.LinearAlgebra.Matrix.Pow


@[path]
private lemma main
  [Add α] [MulZeroOneClass α]
  {n : ℕ}
-- given
  (A : α ^ [n, n])
  (H : Fin n → α)
  (i j : Fin n) :
-- imply
  (A + H • 1) i j = A i j + if (j : ℕ) = (i : ℕ) then H[i] else 0 := by
-- proof
  change A i j + H[j] * (1 : α ^ [n, n]) i j = _
  if e : i = j then
    subst j
    simp
  else
    simp [e, Ne.symm e, Fin.val_inj]


-- created on 2026-12-21
