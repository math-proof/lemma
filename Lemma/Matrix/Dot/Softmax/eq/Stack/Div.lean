import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_DotsoftmaxDivDot_T
import Lemma.Hyperreal.XEq.of.Eq
import Initialize.Tactic.Attr.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Hyperreal
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix Hyperreal
open scoped Matrix
set_option maxHeartbeats 500000


/--
Causal attention written with an explicit normalisation: the banded softmax of `QKᵀ/√d`
applied to `V` is the ratio of the exponential-weighted value sum to the exponential sum
over the causal window `[0, i]`,

\[
\left(\mathrm{softmax}(QK^{\top}/\sqrt d + (\Xi - 1)\infty)\,V\right)_{ia}
\approx
\frac{\sum_{j \le i} e^{Q_i\cdot K_j/\sqrt d}\,V_{ja}}
{\sum_{j \le i} e^{Q_i\cdot K_j/\sqrt d}}.
\]
-/
@[path]
private lemma main
  [NeZero (n : ℕ)]
  {d_z : ℕ}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  let A : ℝ ^ [n, n] := Q * Kᵀ / √(d_z : ℝ)
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part n 0
  ∀ i a,
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - 1) * ∞).softmax *
        Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) i a ≈
      ↑((∑ j : Fin n,
            if decide ((j : ℤ) - (i : ℤ) ≤ 0) then Real.exp (A i j) * V j a else 0) /
          (∑ j' : Fin n,
            if decide ((j' : ℤ) - (i : ℤ) ≤ 0) then Real.exp (A i j') else 0)) := by
-- proof
  intro A Ξ i a
  have hone :
    (𝟙[n, n] : ℝ* ^ [n, n]) = Matrix.of (fun (_ : Fin n) (_ : Fin n) => (1 : ℝ*)) := by
    simp
  have hband :
    (𝟙[n, n] : ℝ* ^ [n, n]).band_part n 0 =
      (𝟙[n, n] : ℝ* ^ [n, n]).band_part (n - 1) 0 := by
    rw [hone, BandPart.of.Ge_Sub_1 (Nat.sub_le n 1)]
  have h :=
    DotSoftmaxAdd_Mul_Infty.eq.Stack_DotsoftmaxDivDot_T (l := n) Q K V i a
  simp only [A, Ξ, hband]
  refine h.trans (XEq.of.Eq ?_)
  have hwin (j : Fin n) :
    decide ((i : ℕ) + 1 - n ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1) =
      decide ((j : ℤ) - (i : ℤ) ≤ 0) := by
    have hi : (i : ℕ) < n := i.isLt
    if hq : (j : ℤ) - (i : ℤ) ≤ 0 then
      rw [decide_eq_true hq,
        decide_eq_true (show (i : ℕ) + 1 - n ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1 by omega)]
    else
      rw [decide_eq_false hq,
        decide_eq_false (fun hc => hq (by omega))]
  simp only [hwin]
  have halg :
    (∑ j : Fin n,
          (if decide ((j : ℤ) - (i : ℤ) ≤ 0) then
              Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i j)
            else 0) /
          (∑ j' : Fin n,
            if decide ((j' : ℤ) - (i : ℤ) ≤ 0) then
                Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i j')
              else 0) *
          V j a) =
        (∑ j : Fin n,
            if decide ((j : ℤ) - (i : ℤ) ≤ 0) then
                Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i j) * V j a
              else 0) /
          (∑ j' : Fin n,
            if decide ((j' : ℤ) - (i : ℤ) ≤ 0) then
                Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i j')
              else 0) := by
    simp only [div_mul_eq_mul_div, ite_mul, zero_mul]
    exact (Finset.sum_div Finset.univ
      (fun j : Fin n =>
        if decide ((j : ℤ) - (i : ℤ) ≤ 0) then
            Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i j) * V j a
          else 0)
      (∑ j' : Fin n,
        if decide ((j' : ℤ) - (i : ℤ) ≤ 0) then
            Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i j')
          else 0)).symm
  rw [halg]


-- created on 2026-11-29
