import Def.Function.Type
import Lemma.Vector.Val.of.SEq
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
  [Add α] [Zero α]
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h : a ≃ b) :
-- imply
  a.sum = b.sum := by
-- proof
  have h := Val.of.SEq h
  cases a
  cases b
  unfold List.Vector.sum
  simp_all

@[path]
private lemma Fun
  [AddCommMonoid α]
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h : a ＝ b) :
-- imply
  a.sum = b.sum := by
-- proof
  obtain ⟨rfl, hh⟩ := h
  rw [eq_of_heq hh]


-- created on 2026-04-24
-- updated on 2026-11-30
