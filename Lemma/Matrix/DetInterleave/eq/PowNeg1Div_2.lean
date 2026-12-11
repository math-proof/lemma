import Lemma.Matrix.DetInterleave.eq.MulPowNeg1Sub_Det
import Lemma.Nat.Delta.eq.Ite
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix Nat Fin


@[path]
private lemma main
  [CommRing α]
  {d : ℕ} :
-- imply
  (d.interleave (α := α)).det = (-1 : α) ^ (d / 2) := by
-- proof
  induction d with
  | zero =>
    rw [Matrix.det_fin_zero, Nat.zero_div, pow_zero]
  | succ d ih =>
    cases d with
    | zero =>
      have hP : (1 : ℕ).interleave (α := α) = (1 : α ^ [2, 2]) := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Nat.interleave, Delta.eq.Ite]
      rw [hP, Matrix.det_one, show (1 : ℕ) / 2 = 0 by omega, pow_zero]
    | succ n =>
      have hd : 1 < n + 2 := by omega
      have hrec := DetInterleave.eq.MulPowNeg1Sub_Det (α := α) (hd := hd)
      have hdim : n + 2 - 1 = n + 1 := Nat.add_sub_cancel (n + 1) 1
      simp [hdim] at hrec
      rw [hrec, ih]
      obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (n + 2)
      ·
        have hn : n + 1 = 2 * k - 1 := by omega
        have hgoal : (n + 2) / 2 = k := by omega
        have hdiv : (2 * k - 1) / 2 = k - 1 := by omega
        rw [hgoal, hn, hdiv]
        have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
        rw [hodd.neg_one_pow]
        obtain ⟨m, hm⟩ | ⟨m, hm⟩ := Nat.even_or_odd k
        ·
          have hkm : Odd (k - 1) := ⟨m - 1, by omega⟩
          have hke : Even k := ⟨m, hm⟩
          rw [hkm.neg_one_pow, hke.neg_one_pow, neg_one_mul, neg_neg]
        ·
          have hkm : Even (k - 1) := ⟨m, by omega⟩
          have hko : Odd k := ⟨m, hm⟩
          rw [hkm.neg_one_pow, hko.neg_one_pow, mul_one]
      ·
        have hn : n + 1 = 2 * k := by omega
        have hgoal : (n + 2) / 2 = k := by omega
        have hdiv : 2 * k / 2 = k := by omega
        rw [hgoal, hn, hdiv, (even_two_mul k).neg_one_pow, one_mul]


-- created on 2026-11-01
-- updated on 2026-12-11
