import Initialize.Tactic.Attr.Basic
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Finset


@[path]
private lemma bin
  {a b : Fin n → α}
  {f : α → Fin n → β}
-- given
  (h : ∀ i : Fin n, a[i] = b[i]) :
-- imply
  ∀ i : Fin n, f a[i] i = f b[i] i := by
-- proof
  intro i
  rw [h i]

@[path]
private lemma main
  {a b : Fin n → β}
  {f : β → γ}
-- given
  (h : ∀ i : Fin n, a[i] = b[i]) :
-- imply
  ∀ i : Fin n, f a[i] = f b[i] := by
-- proof
  intro i
  rw [h i]

@[path]
private lemma const
  {x : Fin n → α}
  {f : α → β}
-- given
  (h : ∀ i : Fin n, x[i] = a) :
-- imply
  ∀ i : Fin n, f x[i] = f a := by
-- proof
  intro i
  rw [h i]


-- created on 2026-07-22
-- updated on 2026-12-17
