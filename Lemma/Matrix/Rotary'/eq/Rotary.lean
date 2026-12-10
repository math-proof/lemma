import Def.FunctionFin_Real.Matrix_Fin_Real
import Lemma.Fin.OfSplit.eq.Ite_Mul2
import Lemma.Fin.ToSplit.eq.Ite_Div_2
import Mathlib
open Fin Matrix Nat


private lemma toSplit_eq_castAdd_iff
  {d : ℕ}
-- given
  (i : Fin (d + d))
  (t : Fin d) :
-- imply
  (i = stepEven t) ↔ (i.toSplit = castAdd d t) := by
-- proof
  constructor
  ·
    intro h
    subst h
    apply Fin.ext
    simp [Fin.toSplit, stepEven, Fin.castAdd]
  ·
    intro h
    apply Fin.ext
    have hv : (i : ℕ) / 2 + (i : ℕ) % 2 * d = (t : ℕ) := by
      simpa [Fin.toSplit, Fin.castAdd] using congrArg Fin.val h
    have hdm := Nat.div_add_mod (i : ℕ) 2
    obtain h2 | h2 := Nat.mod_two_eq_zero_or_one (i : ℕ)
    ·
      simp only [h2, Nat.zero_mul, Nat.add_zero] at hv
      show (i : ℕ) = 2 * (t : ℕ)
      omega
    ·
      simp only [h2, Nat.one_mul] at hv
      show (i : ℕ) = 2 * (t : ℕ)
      omega

private lemma toSplit_eq_natAdd_iff
  {d : ℕ}
-- given
  (i : Fin (d + d))
  (t : Fin d) :
-- imply
  (i = stepOdd t) ↔ (i.toSplit = natAdd d t) := by
-- proof
  constructor
  ·
    intro h
    subst h
    apply Fin.ext
    simp [Fin.toSplit, stepOdd, Fin.natAdd]
    omega
  ·
    intro h
    apply Fin.ext
    have hv : (i : ℕ) / 2 + (i : ℕ) % 2 * d = d + (t : ℕ) := by
      simpa [Fin.toSplit, Fin.natAdd] using congrArg Fin.val h
    have hdm := Nat.div_add_mod (i : ℕ) 2
    obtain h2 | h2 := Nat.mod_two_eq_zero_or_one (i : ℕ)
    ·
      simp only [h2, Nat.zero_mul, Nat.add_zero] at hv
      show (i : ℕ) = 2 * (t : ℕ) + 1
      omega
    ·
      simp only [h2, Nat.one_mul] at hv
      show (i : ℕ) = 2 * (t : ℕ) + 1
      omega

/-- Entrywise form of the interleaved rotary matrix: the `(i, j)` entry of `rotary' θ`
is the `(i.toSplit, j.toSplit)` entry of the half-split rotary matrix. -/
@[path]
private lemma main
  {d : ℕ}
-- given
  (θ : Fin d → ℝ)
  (i j : Fin (d + d)) :
-- imply
  θ.rotary' i j = θ.rotary i.toSplit j.toSplit := by
-- proof
  simp only [Function.rotary', Function.rotary, Function.rotaryOn, Matrix.of_apply,
    toSplit_eq_castAdd_iff, toSplit_eq_natAdd_iff]


-- created on 2026-11-28
-- updated on 2026-12-10
