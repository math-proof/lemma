import Def.LinearAlgebra.Matrix.Exp
import Instance.Data.Fin.Arithmetic
import Instance.LinearAlgebra.Matrix.GetElem
import Instance.LinearAlgebra.Matrix.IsClose
import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax.of.Eq_Stack_Sub.Eq_Stack_Add
import Lemma.Vector.Sum_IteIn_Ico.eq.SumGetSlice
import Syntax.LinearAlgebra.Matrix.Notation
open Hyperreal Matrix Vector
open scoped Matrix
set_option maxHeartbeats 500000


/--
Causal attention with band lower reach `l`: masking the logits `QKᵀ/√d` by the band
`(l - 1, 0)` and applying softmax to `V` gives, for every query row `i`, the
exponential-weighted average of the value rows in the sliding window
`[i + 1 - l, i + 1)`, normalised by the sum of those exponential weights.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  {n d_z : ℕ}
-- given
  (Q K : ℝ ^ [n, d_z])
  (V : Fin n → Fin d_z → ℝ) :
-- imply
  let A : ℝ ^ [n, n] := Q * Kᵀ / √(d_z : ℝ)
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0
  (((A : ℝ* ^ [n, n]) + (Ξ - 1) * ∞).softmax *
      ((Matrix.of V : ℝ ^ [n, d_z]) : ℝ* ^ [n, d_z])) ≈
    ↑([i < n] (A.exp[i][(i + 1 - l : ℕ):(i + 1 : ℕ)] ᵥ*
        V[(i + 1 - l : ℕ):(i + 1 : ℕ)] /
      A.exp[i][(i + 1 - l : ℕ):(i + 1 : ℕ)].sum) : ℝ ^ [n, d_z]) := by
-- proof
  intro A Ξ i j
  refine (DotSoftmaxAdd_Mul_Infty.eq.Stack_Dotsoftmax.of.Eq_Stack_Sub.Eq_Stack_Add
    (l := l) (u := 1) (β := fun i : Fin n => (i + 1 - l : ℕ))
    (ζ := fun i : Fin n => (i + 1 : ℕ)) rfl rfl A V i j).trans
    (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, decide_eq_true_eq, getElem_fin_fin_apply, div_mul_eq_mul_div,
    ← Finset.sum_div]
  have hslice :=
    Sum_IteIn_Ico.eq.SumGetSlice.fun
      A.exp[i]
      (i + 1 - l : ℕ) (i + 1 : ℕ)
  rw [← hslice]
  have hden :
    (∑ x : Fin n, if (i + 1 - l : ℕ) ≤ (x : ℕ) ∧ (x : ℕ) < (i + 1 : ℕ) then Real.exp (A i x) else 0) =
      ∑ k : Fin n, if ↑k ∈ Ico (i + 1 - l : ℕ) (i + 1 : ℕ) then
        A.exp[i][k] else 0 := by
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    exact ite_congr
      (propext (Set.mem_Ico (a := (i + 1 - l : ℕ)) (b := (i + 1 : ℕ)) (x := (k : ℕ))).symm)
      (fun _ => rfl) (fun _ => rfl)
  rw [hden]
  have hnum :
    (∑ k : Fin n,
        (if (i + 1 - l : ℕ) ≤ (k : ℕ) ∧ (k : ℕ) < (i + 1 : ℕ) then
          Real.exp (A i k) else 0) * V k j) =
      A.exp[i][(i + 1 - l : ℕ):(i + 1 : ℕ)] ⬝ᵥ
        (Vᵀ j)[(i + 1 - l : ℕ):(i + 1 : ℕ)] := by
    have hdot :
      A.exp[i][(i + 1 - l : ℕ):(i + 1 : ℕ)] ⬝ᵥ
        (Vᵀ j)[(i + 1 - l : ℕ):(i + 1 : ℕ)] =
        (fun k : Fin n => A.exp[i][k] * V k j)[(i + 1 - l : ℕ):(i + 1 : ℕ)].sum := by
      simp only [dotProduct, Function.sum, finsum_eq_sum_of_fintype, Function.getSliceFin,
        Matrix.getElem_apply, getElem_fin_fin_apply]
      rfl
    rw [hdot, ← Sum_IteIn_Ico.eq.SumGetSlice.fun
      (fun k : Fin n => A.exp[i][k] * V k j)
      (i + 1 - l : ℕ) (i + 1 : ℕ)]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    rw [ite_mul, MulZeroClass.zero_mul]
    simp only [Set.mem_Ico, getElem_fin_fin_apply, Matrix.getElem_apply, Matrix.exp, Exp.exp]
  rw [hnum]
  rfl


-- created on 2026-11-29
-- updated on 2026-12-06
