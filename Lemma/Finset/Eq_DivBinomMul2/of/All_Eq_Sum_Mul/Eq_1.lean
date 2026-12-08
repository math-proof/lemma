import Mathlib.Data.Nat.Notation
import Mathlib.Tactic.TypeStar
import Theorem.GetElem.EqGet.Lt.Nat.FunctionFin
import Theorem.GetElem.EqGet.Fin.FunctionFin
import Theorem.GetElem.EqGet.Nat.FunctionNat
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Notation.Fun
import Initialize.Tactic.Attr.Basic


/--
Closed form of the Catalan recurrence: if `C` satisfies `C[0] = 1` and
`C[n + 1] = ∑_{k < n + 1} C[k] * C[n - k]`, then
`C[n] = (2 n).choose n / (n + 1)` (as rationals).
attribute generated:
- [path](?lemma=Finset.Eq_DivBinomMul2.of.All_Eq_Sum_Mul.Eq_1)
-/
@[path]
private lemma main
  {C : ℕ → ℤ}
  {n : ℕ}
-- given
  (h₀ : C[0] = 1)
  (h₁ : ∀ n, C[n + 1] = ∑ k < (n + 1), C[k] * C[n - k]) :
-- imply
  (C[n] : ℚ) = ((2 * n).choose n : ℚ) / (n + 1) := by
-- proof
  try simp only [Nat.Iio_eq_range] at *
  have hc : ∀ m, C[m] = catalan m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      try simp only [Nat.Iio_eq_range] at *
      cases m with
      | zero =>
        try simp only [Nat.Iio_eq_range] at *
        rw [h₀, catalan_zero]
        rfl
      | succ k =>
        try simp only [Nat.Iio_eq_range] at *
        rw [h₁, catalan_succ, ← Finset.sum_range (fun i => catalan i * catalan (k - i))]
        push_cast
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_range] at hi
        rw [ih i (by omega), ih (k - i) (by omega)]
  rw [hc, eq_div_iff (by positivity)]
  have h := congrArg (Nat.cast : ℕ → ℚ) (succ_mul_catalan_eq_centralBinom n)
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  push_cast at h
  push_cast
  linarith


-- created on 2020-10-21
-- updated on 2026-11-06
