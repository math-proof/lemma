import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Def.Data.Vector.Basic


@[path]
private lemma main
-- given
  (h : n = 1)
  (a : List.Vector α n)
  (b : List.Vector β n)
  (f : α → β → γ):
-- imply
  a.map₂ f b = a.map fun x => f x b[0] := by
-- proof
  subst h
  have ha := a.2
  rw [List.length_eq_one_iff] at ha
  let ⟨x, hx⟩ := ha
  have hb := b.2
  rw [List.length_eq_one_iff] at hb
  let ⟨y, hy⟩ := hb
  have a_eq : a = ⟨[x], by simp⟩ := Subtype.ext hx
  have b_eq : b = ⟨[y], by simp⟩ := Subtype.ext hy
  aesop

@[path]
private lemma Fun
-- given
  (h : n = 1)
  (a : Fin n → α)
  (b : Fin n → β)
  (f : α → β → γ) :
-- imply
  a.map₂ f b = a.map fun x => f x b[0] := by
-- proof
  subst h
  funext i
  fin_cases i
  rfl


-- created on 2025-09-21
-- updated on 2026-11-29
