import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Theorem.SEq.IffSEqS
import Theorem.SEq.SEq.Type
import Theorem.SEq.SEq.SEq
import Theorem.SEq.Eq_CastCongrArg_SymmLeft
import Theorem.SEq.EqCastCongrArg_Left
import Theorem.NotSEq.NotSEq
import Theorem.NotHEq.NotHEq
import Instance.Data.Vector.Vector


@[path]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h : a ≃ b) :
-- imply
  ∀ i : Fin n, a.get i = b.get ⟨i, by rw [← h.left]; simp⟩ := by
-- proof
  let ⟨h_n, h⟩ := h
  intro i
  subst h_n
  simp [HEq.eq h]

@[path]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h : @SEq ℕ (fun k => Fin k → α) n m a b) :
-- imply
  ∀ i : Fin n, a[i] = b[Fin.cast h.left i] := by
-- proof
  let ⟨h_n, h⟩ := h
  intro i
  subst h_n
  simp [HEq.eq h]


-- created on 2025-07-24
-- updated on 2026-11-29
