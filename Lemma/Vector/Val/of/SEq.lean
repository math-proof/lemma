import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Def.Data.Vector.Basic
import Instance.Data.Vector.Vector


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h : a ≃ b) :
-- imply
  a.val = b.val := by
-- proof
  simp [SEq] at h
  aesop

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h : @SEq ℕ (fun k => Fin k → α) n m a b) :
-- imply
  a.val = b.val := by
-- proof
  obtain ⟨rfl, hh⟩ := h
  rw [eq_of_heq hh]


-- created on 2025-05-23
-- updated on 2026-11-29
