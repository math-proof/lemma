import Instance.Data.Fin.Arithmetic
import Lemma.Bool.SEq.is.Eq
import Lemma.Vector.Mul.of.Eq
open Bool Vector


@[path]
private lemma main
  [Mul α]
  {x : List.Vector α n}
  {y : List.Vector α n'}
-- given
  (h : x ≃ y)
  (a : α) :
-- imply
  x * a ≃ y * a := by
-- proof
  have h_n := h.left
  subst h_n
  apply SEq.of.Eq
  apply Mul.of.Eq
  apply Eq.of.SEq h

@[path]
private lemma Fun
  [Mul α]
  {x : Fin n → α}
  {y : Fin n' → α}
-- given
  (h : Function.SEq x y)
  (a : α) :
-- imply
  Function.SEq (x * a) (y * a) := by
-- proof
  have h_n := h.left
  subst h_n
  refine ⟨rfl, heq_of_eq ?_⟩
  rw [eq_of_heq h.right]


-- created on 2025-12-01
-- updated on 2026-12-07
