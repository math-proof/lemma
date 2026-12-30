import Notation.Data.Int.Integers
import Lemma.Bool.BFn_Ite.is.Imp.Imp
import Lemma.Bool.Imp.Cond
import Lemma.Int.FDiv.eq.Ite__Ite__Ite__Ite__Ite
open Bool Int


@[path]
private lemma main
  {n d : ℤ} :
-- imply
  n // d =
    if n = 0 then
      0
    else if n ≥ 0 ∧ d ≥ 0 then
      n / d
    else if n > 0 ∧ d < 0 then
      (-((n - 1) / -d + 1))
    else if n < 0 ∧ d = 0 then
      0
    else if n < 0 ∧ d > 0 then
      (-((-n - 1) / d + 1))
    else
      (-n / -d) := by
-- proof
  -- Split the proof into cases based on the conditions provided.
  rw [BFn_Ite.is.Imp.Imp (R := Eq)]
  constructor
  ·
    intro h
    rw [h]
    norm_num
  ·
    apply Imp.Cond
    apply FDiv.eq.Ite__Ite__Ite__Ite__Ite


-- created on 2025-03-21
-- updated on 2026-12-30
