import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax
import Lemma.Hyperreal.XEq.of.Eq
import Initialize.Tactic.Attr.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Hyperreal
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
open Matrix Hyperreal
open scoped Matrix
set_option maxHeartbeats 800000


/--
The banded softmax of `A` applied to `V` only sees the sliding window
`[β_i, ζ_i) = [i + 1 - l, i + u)`:

\[
\left(\mathrm{softmax}(A + (\Xi - 1)\infty)\,V\right)_{ia}
\approx
\sum_{\beta_i \le j < \zeta_i}
  \frac{e^{A_{ij}}}{\sum_{\beta_i \le j' < \zeta_i} e^{A_{ij'}}}\,V_{ja}.
\]
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n d_z : ℕ}
-- given
  (β ζ : Fin n → ℕ)
  (h_β : β = fun i => (i : ℕ) + 1 - l)
  (h_ζ : ζ = fun i => (i : ℕ) + u)
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1)
  ∀ i a,
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - 1) * ∞).softmax *
        Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) i a ≈
      ↑(∑ j : Fin n,
        (if decide (β i ≤ (j : ℕ) ∧ (j : ℕ) < ζ i) then Real.exp (A i j) else 0) /
        (∑ j' : Fin n,
          if decide (β i ≤ (j' : ℕ) ∧ (j' : ℕ) < ζ i) then Real.exp (A i j') else 0) *
          V j a) := by
-- proof
  intro Ξ i a
  subst h_β h_ζ
  have h :=
    DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax (l := l) (u := u) (n := n) (d_z := d_z) A V i a
  refine h.trans (XEq.of.Eq ?_)
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  have hiff (j : Fin n) :
      decide (-((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ)) =
        decide ((i : ℕ) + 1 - l ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + u) := by
    have hlz : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by
      rw [Nat.cast_sub hl]
      norm_num
    have huz : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by
      rw [Nat.cast_sub hu]
      norm_num
    by_cases hq : (i : ℕ) + 1 - l ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + u
    ·
      rw [decide_eq_true hq,
        decide_eq_true (show -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) from by omega)]
    ·
      rw [decide_eq_false hq,
        decide_eq_false (fun hc => hq (by omega))]
  simp only [hiff]


-- created on 2026-11-29
