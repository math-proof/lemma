import Lemma.Matrix.BandPart.eq.Stack_BoolIn_Icc
import Syntax.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Set.Defs
open Matrix Set
open scoped Matrix


/--
Once the lower reach \(l\) covers the whole first axis, widening it from \(n-1\) to any larger
value leaves the band of the all-ones matrix unchanged:

\[
(\mathbf{1}_{n \times m})_{\mathrm{band\_part}(l,u)}
=(\mathbf{1}_{n \times m})_{\mathrm{band\_part}(n-1,u)}
\qquad (l \ge n-1).
\]
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
  {n m l u : ℕ}
-- given
  (h : l ≥ n - 1) :
-- imply
  (Matrix.of fun (_ : Fin n) (_ : Fin m) => (1 : α)).band_part l u =
    (Matrix.of fun (_ : Fin n) (_ : Fin m) => (1 : α)).band_part (n - 1) u := by
-- proof
  rw [BandPart.eq.Stack_BoolIn_Icc, BandPart.eq.Stack_BoolIn_Icc]
  ext i j
  have hji : (j - i : ℤ) ≥ -((n - 1 : ℕ) : ℤ) := by
    have hi : (i : ℤ) ≤ ↑((n - 1 : ℕ)) := by
      simp [Nat.cast_le]
      exact Nat.le_pred_of_lt i.isLt
    have hj : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
    linarith
  have hl : ((n - 1 : ℕ) : ℤ) ≤ (l : ℤ) := Nat.cast_le.mpr h
  have h_arith : ((i : ℤ) ≤ (j : ℤ) + (l : ℤ) ∧ (j : ℤ) ≤ (u : ℤ) + (i : ℤ)) ↔
      ((i : ℤ) ≤ (j : ℤ) + ((n - 1 : ℕ) : ℤ) ∧ (j : ℤ) ≤ (u : ℤ) + (i : ℤ)) := by
    constructor
    ·
      rintro ⟨h1, h2⟩
      exact ⟨by linarith, h2⟩
    ·
      rintro ⟨h1, h2⟩
      exact ⟨by linarith, h2⟩
  simp [h_arith]


-- created on 2026-11-29
