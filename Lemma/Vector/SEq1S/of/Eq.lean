import Theorem.SEq.SEq.Type
import Initialize.Tactic.Attr.Basic
import Instance.Data.Vector.Basic.Arithmetic
import Instance.HEqual.FunctionFin.FunctionFin


@[path]
private lemma main
  [One α]
-- given
  (h : n = n') :
-- imply
  (1 : List.Vector α n) ≃ (1 : List.Vector α n') := by
-- proof
  aesop

@[path]
private lemma Fun
  [One α]
-- given
  (h : n = n') :
-- imply
  (1 : Fin n → α) ＝ (1 : Fin n' → α) := by
-- proof
  refine ⟨h, ?_⟩
  subst h
  rfl


-- created on 2025-11-05
-- updated on 2026-12-07
