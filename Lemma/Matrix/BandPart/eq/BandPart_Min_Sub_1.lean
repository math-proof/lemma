import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Initialize.Tactic.Attr.Basic
import Mathlib.Data.Matrix.Basic
import Syntax.Term.Pow_Prod
open Matrix
open scoped Matrix


/--
For a matrix with `m` rows, lowering the band reach below `m - 1` changes nothing, since no entry
has `(j : ℤ) - (i : ℤ)` below `-((m - 1 : ℕ) : ℤ)`; the upper reach is unrestricted.
-/
@[path]
private lemma main
  [Zero α]
  {m n : ℕ}
-- given
  (X : α ^ (m × n))
  (l u : ℕ) :
-- imply
  X.band_part l u = X.band_part (min l (m - 1)) u := by
-- proof
  ext i j
  simp only [BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply]
  have hΔ : -(l : ℤ) ≤ (j : ℤ) - (i : ℤ) ↔ -((min l (m - 1) : ℕ) : ℤ) ≤
      (j : ℤ) - (i : ℤ) := by
    if h : l ≤ m - 1 then
      rw [Nat.min_eq_left h]
    else
      rw [Nat.min_eq_right (Nat.le_of_lt (Nat.not_le.mp h))]
      have hi : (i : ℤ) ≤ ↑((m - 1 : ℕ)) := by
        simp [Nat.cast_le]
        exact Nat.le_pred_of_lt i.isLt
      have hj : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
      have hl : ((m - 1 : ℕ) : ℤ) ≤ (l : ℤ) :=
        Nat.cast_le.mpr (Nat.le_of_lt (Nat.not_le.mp h))
      constructor <;> intro h' <;> linarith
  refine if_congr ?_ rfl rfl
  constructor
  ·
    rintro ⟨h1, h2, _⟩
    exact ⟨hΔ.mp h1, h2, one_dvd _⟩
  ·
    rintro ⟨h1, h2, _⟩
    exact ⟨hΔ.mpr h1, h2, one_dvd _⟩


-- created on 2022-01-01
-- updated on 2026-12-25
