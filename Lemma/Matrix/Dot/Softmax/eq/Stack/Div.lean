import Def.LinearAlgebra.Matrix.Exp
import Instance.LinearAlgebra.Matrix.Div
import Instance.LinearAlgebra.Matrix.GetElem
import Lemma.Matrix.BandPart.of.Ge_Sub_1
import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_DotsoftmaxDivDot_T
import Lemma.Vector.Sum_IteIn_Ico.eq.SumGetSlice
import Lemma.Hyperreal.XEq.of.Eq
import Initialize.Tactic.Attr.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Hyperreal
import Syntax.LinearAlgebra.Matrix.Ones
import Syntax.LinearAlgebra.Matrix.Pow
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
    DotSoftmaxAdd_Mul_Infty.eq.Stack_DotsoftmaxDivDot_T (l := n) Q K V i a
  simp only [A, Ξ, hband]
  refine h.trans (XEq.of.Eq ?_)
  simp only [decide_eq_true_eq, Matrix.exp, Exp.exp]
  have hwin (j : Fin n) :
    (i : ℕ) + 1 - n ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℤ) - (i : ℤ) ≤ 0 := by
    have hi : (i : ℕ) < n := i.isLt
    constructor <;> intro hq <;> omega
  simp only [hwin, ite_mul, MulZeroClass.zero_mul]
  rw [← Sum_IteIn_Ico.eq.SumGetSlice
    (List.Vector.ofFn (Q * Kᵀ / √(d_z : ℝ)).exp[i])
    ((i : ℕ) + 1 - n) ((i : ℕ) + 1)]
  have hdiv :
    (∑ k : Fin n, if ↑k ∈ Ico ((i : ℕ) + 1 - n) ((i : ℕ) + 1) then
      (List.Vector.ofFn (Q * Kᵀ / √(d_z : ℝ)).exp[i])[k] else 0) =
      ∑ x : Fin n, if (x : ℤ) - (i : ℤ) ≤ 0 then
        Real.exp ((Q * Kᵀ / √(d_z : ℝ)) i x) else 0 := by
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    exact ite_congr (propext ((Set.mem_Ico).trans (hwin k))) (fun _ => by simp [List.Vector.getElem_def, List.Vector.toList_ofFn, List.getElem_ofFn, Matrix.exp, Exp.exp, Matrix.div_apply]) (fun _ => rfl)
  rw [hdiv]


-- created on 2026-11-29
-- updated on 2026-11-30
