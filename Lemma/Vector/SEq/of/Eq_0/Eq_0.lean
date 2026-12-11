import Lemma.Vector.SEq.of.Val
import Instance.HEqual.FunctionFin.FunctionFin
open Vector


@[path]
private lemma main
-- given
  (h_m : m = 0)
  (h_n : n = 0)
  (a : List.Vector α m)
  (b : List.Vector α n) :
-- imply
  a ≃ b := by
-- proof
  subst h_m h_n
  apply SEq.of.Val
  aesop

@[path]
private lemma Fun
-- given
  (h_m : m = 0)
  (h_n : n = 0)
  (a : Fin m → α)
  (b : Fin n → α) :
-- imply
  a ＝ b := by
-- proof
  subst h_m h_n
  refine ⟨rfl, ?_⟩
  apply heq_of_eq
  funext i
  exact Fin.elim0 i


-- created on 2025-11-07
-- updated on 2026-12-05
