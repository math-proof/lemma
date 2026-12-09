import Def.Function.Type
import Def.LinearAlgebra.Matrix.BandPart
import Initialize.Tactic.Attr.Basic
import Lemma.Matrix.Lt0Sum.is.LeCeil_FloorDivSubMin_Add
import Lemma.Rat.LeCeil_Floor.is.Any_And_Dvd_AddSub
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Data.Matrix.Basic
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix Rat Set


/--
The row sum of the undilated band of the all-ones matrix is positive whenever the row index stays
within `n - 1 + l`, so the band reaches at least one column of that row.
-/
@[path]
private lemma main
  [AddCommMonoidWithOne α]
  [PartialOrder α]
  [ZeroLEOneClass α]
  [IsOrderedCancelAddMonoid α]
  [NeZero (1 : α)]
  [NeZero n]
  {m l u : ℕ}
  {i : Fin m}
-- given
  (h : (i : ℕ) ≤ n - 1 + l) :
-- imply
  0 < ∑ j : Fin n, ((𝟙[m, n] : α ^ [m, n]).band_part l u) i j := by
-- proof
  let j : Fin n := if hlt : (i : ℕ) < n then ⟨(i : ℕ), hlt⟩ else ⟨n - 1, Nat.pred_lt (NeZero.ne n)⟩
  have hband : (j - i : ℤ) ∈ Icc (-(l : ℤ)) u := by
    obtain hi | hi := Nat.lt_or_ge (i : ℕ) n
    ·
      simp only [j, hi, dite_true, Set.mem_Icc, Fin.val_mk]
      constructor <;> linarith
    ·
      have hjn : j = ⟨n - 1, Nat.pred_lt (NeZero.ne n)⟩ := by
        dsimp [j]
        split_ifs
        ·
          grind
        ·
          rfl
      rw [hjn, Set.mem_Icc, Fin.val_mk]
      have hle : (i : ℤ) ≤ ↑(n - 1) + l := by
        have := h
        omega
      constructor
      ·
        linarith
      ·
        omega
  rw [← finsum_eq_sum_of_fintype, ← Function.sum]
  apply (Lt0Sum.of.LeCeil_FloorDivSubMin_Add (i := i))
  apply LeCeil_Floor.of.Any_And_Dvd_AddSub ⟨j, hband, one_dvd _⟩


-- created on 2026-12-09
