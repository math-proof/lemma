import Theorem.Logic.SEq
import Instance.Data.Fin.Arithmetic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  [Zero α]
-- given
  (h : n = n') :
-- imply
  (0 : List.Vector α n) ≃ (0 : List.Vector α n') := by
-- proof
  aesop

@[path]
private lemma Fun
  [Zero α]
-- given
  (h : n = n') :
-- imply
  (0 : Fin n → α) ≃ (0 : Fin n' → α) := by
-- proof
  refine ⟨h, ?_⟩
  subst h
  rfl


-- created on 2025-11-05
-- updated on 2026-11-29
