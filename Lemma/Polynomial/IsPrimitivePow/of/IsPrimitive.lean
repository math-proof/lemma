module
public import Initialize.Tactic.Attr.Basic
public import Mathlib
public import Def.NumberTheory.RothAuxiliary
open MathlibExt.NumberTheory.RothAuxiliary
open Polynomial
public section


@[path]
private lemma main
  (P : ℤ[X])
  (k : ℕ)
-- given
  (hP : P.IsPrimitive) :
-- imply
  (P ^ k).IsPrimitive := by
-- proof
  induction k with
  | zero =>
    simp [pow_zero]
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hP


-- created on 2026-10-21
-- updated on 2026-11-29
