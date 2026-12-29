import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Initialize.Tactic.Attr.Basic
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
Once the lower reach `l` covers every row (`l ≥ m - 1`), no entry has `(j : ℤ) - (i : ℤ)`
below `-(l : ℤ)`, so the lower cut and the unit dilation are vacuous and the band collapses
to the upper cut `tril u`.
-/
@[path]
private lemma main
  [Zero α]
  {m n l u : ℕ}
-- given
  (X : α ^ (m × n))
  (h : l ≥ m - 1) :
-- imply
  X.band_part l u = X.tril u := by
-- proof
  ext i j
  simp only [BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.tril, Matrix.masked_fill,
    Matrix.of_apply, Nat.cast_one, one_dvd, and_true, decide_eq_true_eq]
  have hi : (i : ℤ) ≤ ↑(m - 1 : ℕ) := by
    simp only [Nat.cast_le]
    exact Nat.le_pred_of_lt i.isLt
  have hΔ : -(l : ℤ) ≤ (j : ℤ) - (i : ℤ) := by
    have hl : ((m - 1 : ℕ) : ℤ) ≤ (l : ℤ) := Nat.cast_le.mpr h
    linarith [Int.natCast_nonneg j]
  if hu : (j : ℤ) - (i : ℤ) ≤ (u : ℤ) then
    simp [hu, hΔ, not_lt.mpr hu]
  else
    simp [hu, not_le.mp hu]


-- created on 2026-12-25
