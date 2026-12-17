import Lemma.Complex.Norm.eq.SqrtAddSquareS
import Lemma.Real.EqSqrt_0.is.Le_0
import Lemma.Int.AddSquareS.ge.Zero
import Lemma.Nat.Eq.of.Le.Le
import Lemma.Complex.Eq.Eq_Im.Eq_Re
import Lemma.Int.Eq_0.and.Eq_0.of.AddSquareS.eq.Zero
open Nat Complex Int Real


@[path]
private lemma main
  {z : ℂ}
-- given
  (h : ‖z‖ = 0) :
-- imply
  z = 0 := by
-- proof
  have := Norm.eq.SqrtAddSquareS (z := z)
  rw [h] at this
  have h_Le_0 := Le_0.of.EqSqrt_0 this.symm
  have h_Ge_0 := AddSquareS.ge.Zero (a := re z) (b := im z)
  have := Eq.of.Le.Le h_Le_0 h_Ge_0
  have ⟨left, right⟩ := Eq_0.and.Eq_0.of.AddSquareS.eq.Zero this
  apply Eq.Eq_Im.Eq_Re <;>
  ·
    simp
    assumption


-- created on 2018-03-16
-- updated on 2026-12-17
