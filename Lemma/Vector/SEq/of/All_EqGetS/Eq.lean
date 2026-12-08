import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Instance.Data.Vector.Vector
import Lemma.Vector.Eq.of.Eq_Cast.Eq
open Vector


/--
attribute generated:
- [path](?lemma=Vector.SEq.of.All_EqGetS.Eq)
- [fin 2](?lemma=Vector.SEq.of.All_EqGetS.Eq)
-/
@[path, fin 2]
private lemma main
  {a : List.Vector α n}
  {b : List.Vector α m}
-- given
  (h_n : n = m)
  (h : ∀ i : Fin n, a[i] = b[i]) :
-- imply
  a ≃ b := by
-- proof
  apply Eq.of.Eq_Cast.Eq h_n.symm
  have h := h
  aesop

@[path, Fun 2]
private lemma Fun
  {a : Fin n → α}
  {b : Fin m → α}
-- given
  (h_n : n = m)
  (h : ∀ i : Fin n, a[i] = b[i.cast h_n]) :
-- imply
  @SEq ℕ (fun k => Fin k → α) n m a b := by
-- proof
  subst h_n
  refine ⟨rfl, ?_⟩
  apply heq_of_eq
  funext i
  simpa [Fin.cast_eq_self] using h i


-- created on 2025-07-11
-- updated on 2026-11-30
