import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Initialize.Tactic.Attr.Basic
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.LinearAlgebra.Matrix.Ones
import Mathlib.Order.Interval.Set.Defs
open Matrix Set
open scoped Matrix


/--
For the dilated band of the all-ones matrix, an entry survives exactly when its column-row
offset lies between `-l` and `u` and the step `d` divides that offset shifted by `l`; otherwise
it is zero.
-/
@[path]
private lemma main
  [AddMonoidWithOne α]
-- given
  (m n l u d : ℕ) :
-- imply
  (𝟙[m, n] : Matrix (Fin m) (Fin n) α).band_part l u d =
    [i < m][j < n]
      (↑(Bool.toNat ((j - i : ℤ) ∈ Icc (-(l : ℤ)) u ∧ (d : ℤ) ∣ (j - i : ℤ) + l)) : α) := by
-- proof
  ext i j
  simp only [BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply, Nat.cast_one]
  if h : (j - i : ℤ) ∈ Icc (-(l : ℤ)) u ∧ (d : ℤ) ∣ (j - i : ℤ) + l then
    have hcond : -(l : ℤ) ≤ (j - i : ℤ) ∧ (j - i : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (j - i : ℤ) + l :=
      ⟨(Set.mem_Icc.mp h.1).1, (Set.mem_Icc.mp h.1).2, h.2⟩
    rw [ite_eq_left hcond, decide_eq_true h]
    simp
  else
    have hcond : ¬ (-(l : ℤ) ≤ (j - i : ℤ) ∧ (j - i : ℤ) ≤ (u : ℤ) ∧
        (d : ℤ) ∣ (j - i : ℤ) + l) := by
      intro hc
      exact h ⟨Set.mem_Icc.mpr ⟨hc.1, hc.2.1⟩, hc.2.2⟩
    rw [ite_eq_right hcond, decide_eq_false h]
    simp


-- created on 2026-12-09
-- updated on 2026-12-25
