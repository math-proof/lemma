import Notation.Data.Int.Integers
import Initialize.Tactic.Attr.Basic


@[path]
private lemma main
  {n d : ℤ} :
-- imply
  n = n // d * d + n.fmod d := by
-- proof
  apply Eq.symm
  rw [mul_comm]
  apply Int.mul_fdiv_add_fmod n d


-- created on 2025-03-21
-- updated on 2026-12-04
