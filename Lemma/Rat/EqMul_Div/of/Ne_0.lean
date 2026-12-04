module
public import Lemma.Rat.EqMulDiv.of.Ne_0
open Rat


@[path]
private lemma main
  [CommGroupWithZero α]
-- given
  (h : a ≠ 0)
  (b : α) :
-- imply
  a * (b / a) = b := by
-- proof
  rw [mul_comm]
  apply EqMulDiv.of.Ne_0 h


-- created on 2025-04-02
-- updated on 2026-12-04
