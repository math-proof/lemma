import Instance.Data.Vector.Vector
import Lemma.Vector.HEq.is.HEqValS.of.Eq
import Lemma.List.Eq.of.HEq
open Vector List


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h₀ : n = m)
  (h₁ : HEq a b) :
-- imply
  a.val = b.val := by
-- proof
  have := HEqValS.of.HEq.Eq h₀ h₁
  apply Eq.of.HEq this

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h₀ : n = m)
  (h₁ : HEq a b) :
-- imply
  a.val = b.val := by
-- proof
  subst h₀
  rw [eq_of_heq h₁]


-- created on 2025-05-21
-- updated on 2026-11-30
