import Initialize.Tactic.Attr.Basic
import Syntax.LinearAlgebra.Matrix.Pow
import Notation.Algebra.Power
open Polynomial


/--
[Matrix_pow_five_eq_one_of_trace_sq_add_trace_sub_one](https://github.com/anthropics/fermats-last-theorem/blob/main/P2M/Sol/S_Matrix_pow_five_eq_one_of_trace_sq_add_trace_sub_one.lean)
-/

private lemma pow_five_aux
  [CommRing R]
  {g : R ^ [2, 2]}
-- given
  (h_det : g.det = 1)
  (h_t : g.trace² + g.trace - 1 = 0) :
-- imply
  g ^ 5 = 1 := by
-- proof
  nontriviality R
  set t := g.trace with ht_def
  have e1 : (C t : R[X])⁴ - 3 * C t ^ 2 + 1 = 0 := by
    have : t⁴ - 3 * t² + 1 = 0 := by linear_combination (t² - t - 1) * h_t
    have h__af := (congrArg (C : R → R[X]) this)
    simp at h__af
    exact h__af
  have e2 : (C t : R[X])³ - 2 * C t + 1 = 0 := by
    have : t³ - 2 * t + 1 = 0 := by linear_combination (t - 1) * h_t
    have h__af := (congrArg (C : R → R[X]) this)
    simp at h__af
    exact h__af
  have key : (X ^ 5 - 1 : R[X]) =
      g.charpoly * (X³ + C t * X² + (C t ^ 2 - 1) * X + (C t ^ 3 - 2 * C t)) := by
    rw [Matrix.charpoly_fin_two, h_det, map_one]
    linear_combination X * e1 - e2
  have h := g.aeval_self_charpoly
  have : aeval g (X ^ 5 - 1 : R[X]) = 0 := by rw [key, map_mul, h, zero_mul]
  simpa [sub_eq_zero] using this
@[path]
private lemma main
  [CommRing R]
  {g : R ^ [2, 2]}
-- given
  (h_det : g.det = 1)
  (h_t : g.trace² + g.trace - 1 = 0) :
-- imply
  g ^ 5 = 1 :=
-- proof
  pow_five_aux (g := g) h_det h_t


-- created on 2026-10-05
