module
public import Lemma.Fin.Any_EqAddMul.Lt_Mul
open Nat Fin


@[path]
private lemma main
  {m n : ℕ}
-- given
  (h : t < m * n) :
-- imply
  ∃ (i : Fin m) (j : Fin n), t = i * n + j := by
-- proof
  have := Any_EqAddMul.Lt_Mul h
  aesop


-- created on 2025-12-01
-- updated on 2026-12-17
