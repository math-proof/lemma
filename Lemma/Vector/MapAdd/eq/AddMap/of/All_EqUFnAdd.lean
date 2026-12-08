import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Lemma.Vector.GetAdd.eq.AddGetS
open Vector


@[path]
private lemma main
  [Add α]
  [Add β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a + b) = f a + f b)
  (a b : List.Vector α n) :
-- imply
  (a + b).map f = a.map f + b.map f := by
-- proof
  ext i
  simp [GetAdd.eq.AddGetS.fin]
  rw [hf]

@[path]
private lemma Fun
  [Add α]
  [Add β]
  {f : α → β}
-- given
  (hf : ∀ x y, f (x + y) = f x + f y)
  (a b : Fin n → α) :
-- imply
  (a + b).map f = a.map f + b.map f := by
-- proof
  ext i
  exact hf a[i] b[i]


-- created on 2026-08-08
-- updated on 2026-11-30
