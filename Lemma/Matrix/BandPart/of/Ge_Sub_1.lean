import Lemma.Matrix.BandPartGet1.eq.Stack_ToNatIn_IccNeg
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Ones
import Mathlib.Order.Interval.Set.Defs
open Matrix Set
open scoped Matrix


/--
For an `m`-row all-ones matrix, the lower reach `m - 1` already admits every column below every
row, so any larger lower reach yields the same band; the upper reach is unrestricted.
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
  {m n l u : ℕ}
-- given
  (h : l ≥ m - 1) :
-- imply
  (𝟙[m, n] : Matrix (Fin m) (Fin n) α).band_part l u =
    (𝟙[m, n] : Matrix (Fin m) (Fin n) α).band_part (m - 1) u := by
-- proof
  rw [BandPartGet1.eq.Stack_ToNatIn_IccNeg, BandPartGet1.eq.Stack_ToNatIn_IccNeg]
  ext i j
  have hji : (j - i : ℤ) ≥ -((m - 1 : ℕ) : ℤ) := by
    have hi : (i : ℤ) ≤ ↑((m - 1 : ℕ)) := by
      simp [Nat.cast_le]
      exact Nat.le_pred_of_lt i.isLt
    have hj : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
    linarith
  have hl : ((m - 1 : ℕ) : ℤ) ≤ (l : ℤ) := Nat.cast_le.mpr h
  have h_arith : ((i : ℤ) ≤ (j : ℤ) + (l : ℤ) ∧ (j : ℤ) ≤ (u : ℤ) + (i : ℤ)) ↔
      ((i : ℤ) ≤ (j : ℤ) + ((m - 1 : ℕ) : ℤ) ∧ (j : ℤ) ≤ (u : ℤ) + (i : ℤ)) := by
    constructor
    ·
      rintro ⟨h1, h2⟩
      exact ⟨by linarith, h2⟩
    ·
      rintro ⟨h1, h2⟩
      exact ⟨by linarith, h2⟩
  have hmem : (j - i : ℤ) ∈ Icc (-(l : ℤ)) u ↔
      (j - i : ℤ) ∈ Icc (-((m - 1 : ℕ) : ℤ)) u := by
    simp only [Set.mem_Icc]
    constructor <;> intro hq <;> exact ⟨by linarith, hq.2⟩
  apply congrArg (fun b : Bool => (b.toNat : α))
  simp [hmem]


-- created on 2026-11-29
-- updated on 2026-12-09
