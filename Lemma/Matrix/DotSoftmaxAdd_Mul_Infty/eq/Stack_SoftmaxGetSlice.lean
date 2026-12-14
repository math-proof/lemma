import Lemma.Matrix.BandPart.of.Ge_Sub_1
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
For a lower-triangular causal mask the banded softmax of `A` applied to `V` is infinitesimally
close to the ordinary softmax over the causal window `[0, i]` of each row:

\[
\left(\mathrm{softmax}(A + (\Xi - 1)\infty)\,V\right)_{ia}
\approx
\sum_{j \le i}
  \frac{e^{A_{ij}}}{\sum_{j' \le i} e^{A_{ij'}}}\,V_{ja}.
\]
-/
@[path]
private lemma main
  [NeZero (n : ℕ)]
  {d_z : ℕ}
-- given
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part n 0
  ∀ i a,
    (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + (Ξ - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax *
        Matrix.of fun (p : Fin n) (q : Fin d_z) => (V p q : ℝ*)) i a ≈
      ↑(∑ j : Fin n,
        (if decide ((j : ℤ) - (i : ℤ) ≤ 0) then Real.exp (A i j) else 0) /
        (∑ j' : Fin n,
          if decide ((j' : ℤ) - (i : ℤ) ≤ 0) then Real.exp (A i j') else 0) *
          V j a) := by
-- proof
  intro Ξ i a
  have hone :
    (𝟙[n, n] : ℝ* ^ [n, n]) = Matrix.of (fun (_ : Fin n) (_ : Fin n) => (1 : ℝ*)) := by
    simp
  have h :=
    DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax (l := n) (u := 1) (n := n) (d_z := d_z) A V i a
  rw [hone] at h
  simp only [Ξ, hone, BandPart.of.Ge_Sub_1 (Nat.sub_le n 1)]
  refine h.trans (XEq.of.Eq ?_)
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hP (j : Fin n) : -((n - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) := by
    have hi : (i : ℤ) ≤ (n : ℤ) - 1 := by
      have := i.isLt
      omega
    have hj : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
    have hn1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
      rw [Nat.cast_sub hn]
      norm_num
    omega
  have hiff (j : Fin n) :
    decide (-((n - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
        (j : ℤ) - (i : ℤ) ≤ ((1 - 1 : ℕ) : ℤ)) =
      decide ((j : ℤ) - (i : ℤ) ≤ 0) := by
    if hq : (j : ℤ) - (i : ℤ) ≤ 0 then
      rw [decide_eq_true hq,
        decide_eq_true (show -((n - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ ((1 - 1 : ℕ) : ℤ) from ⟨hP j, by simpa using hq⟩)]
    else
      rw [decide_eq_false hq,
        decide_eq_false (fun hc => hq (by simpa using hc.2))]
  simp only [hiff]


-- created on 2026-11-29
-- updated on 2026-12-14
