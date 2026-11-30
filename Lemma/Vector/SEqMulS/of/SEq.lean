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
  (h : x ≃ y)
  (a : α) :
-- imply
  x * a ≃ y * a := by
-- proof
  have h_n := h.left
  subst h_n
  have hx : x = y := Eq.of.SEq h
  apply SEq.of.Eq
  exact congrArg (fun z : Fin n → α => z * a) hx


-- created on 2025-12-01
-- updated on 2026-11-30
