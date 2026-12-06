import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_DotsoftmaxDivDot_T
open Matrix Hyperreal Vector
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
    DotSoftmaxAdd_Mul_Infty.eq.Stack_DotsoftmaxDivDot_T (l := n) Q K V
  simp only [A, Ξ, hband]
  have hia := h i a
  simp only [Matrix.of_apply] at hia
  refine hia.trans (XEq.of.Eq ?_)
  simp only [decide_eq_true_eq]
  have hwin (j : Fin n) :
    (i : ℕ) + 1 - n ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℤ) - (i : ℤ) ≤ 0 := by
    have hi : (i : ℕ) < n := i.isLt
    constructor <;> intro hq <;> omega
  set E : ℝ ^ [n, n] := (Q * Kᵀ / √(d_z : ℝ)).exp
  have hrow :
    (E[i][(i + 1 - n : ℕ):(i + 1 : ℕ)] ᵥ*
        Function.getSliceFin V
          ⟨((i + 1 - n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ /
      E[i][(i + 1 - n : ℕ):(i + 1 : ℕ)].sum) a =
      E[i][(i + 1 - n : ℕ):(i + 1 : ℕ)] ⬝ᵥ
        (Vᵀ a)[(i + 1 - n : ℕ):(i + 1 : ℕ)] /
      E[i][(i + 1 - n : ℕ):(i + 1 : ℕ)].sum := rfl
  rw [hrow]
  have hdot :
    E[i][(i + 1 - n : ℕ):(i + 1 : ℕ)] ⬝ᵥ (Vᵀ a)[(i + 1 - n : ℕ):(i + 1 : ℕ)] =
      (fun k : Fin n => E[i][k] * V k a)[(i + 1 - n : ℕ):(i + 1 : ℕ)].sum := by
    simp only [dotProduct, Function.sum, finsum_eq_sum_of_fintype, Function.getSliceFin,
      Matrix.getElem_apply, Matrix.transpose_apply, getElem_fin_fin_apply]
  have hnum :
    E[i][(i + 1 - n : ℕ):(i + 1 : ℕ)] ⬝ᵥ (Vᵀ a)[(i + 1 - n : ℕ):(i + 1 : ℕ)] =
      ∑ x : Fin n, if (x : ℤ) - (i : ℤ) ≤ 0 then
        Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i x) * V x a else 0 := by
    rw [hdot, ← Sum_IteIn_Ico.eq.SumGetSlice.fun
      (fun k : Fin n => E[i][k] * V k a) (i + 1 - n : ℕ) (i + 1 : ℕ)]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    simp only [Set.mem_Ico, hwin k, getElem_fin_fin_apply, Matrix.getElem_apply, E,
      Matrix.exp, Exp.exp]
  have hden :
    E[i][(i + 1 - n : ℕ):(i + 1 : ℕ)].sum =
      ∑ x : Fin n, if (x : ℤ) - (i : ℤ) ≤ 0 then
        Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i x) else 0 := by
    rw [← Sum_IteIn_Ico.eq.SumGetSlice.fun
      E[i] (i + 1 - n : ℕ) (i + 1 : ℕ)]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    simp only [Set.mem_Ico, hwin k, getElem_fin_fin_apply, Matrix.getElem_apply, E,
      Matrix.exp, Exp.exp]
  rw [hnum, hden]


-- created on 2026-11-29
-- updated on 2026-12-06
