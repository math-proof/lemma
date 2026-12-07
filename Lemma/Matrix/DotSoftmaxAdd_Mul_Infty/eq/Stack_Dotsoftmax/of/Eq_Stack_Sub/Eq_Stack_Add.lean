import Def.LinearAlgebra.Matrix.Exp
import Instance.Data.Fin.Arithmetic
import Instance.LinearAlgebra.Matrix.GetElem
import Instance.LinearAlgebra.Matrix.IsClose
import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax
import Lemma.Vector.Sum_IteIn_Ico.eq.SumGetSlice
import Syntax.LinearAlgebra.Matrix.Notation
open Matrix Hyperreal Vector
open scoped Matrix
set_option maxHeartbeats 800000


/--
The banded softmax of `A` applied to `V` only sees the sliding window
`[β_i, ζ_i) = [i + 1 - l, i + u)`. Each output row is the sliced exponential-weighted
value row normalised by the sum of the sliced exponential weights.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n d_z : ℕ}
-- given
  (A : ℝ ^ [n, n])
  (V : ℝ ^ [n, d_z]) :
-- imply
  let β (i : Fin n) : ℕ := (i : ℕ) + 1 - l
  let ζ (i : Fin n) : ℕ := (i : ℕ) + u
  let Ξ := (𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1)
  (((A : ℝ* ^ [n, n]) + (Ξ - 1) * ∞).softmax *
      (V : ℝ* ^ [n, d_z])) ≈
    ↑([i < n] (A.exp[i][β[i]:ζ[i]] ᵥ* V[β[i]:ζ[i]] /
      A.exp[i][β[i]:ζ[i]].sum) : ℝ ^ [n, d_z]) := by
-- proof
  intro β ζ Ξ i j
  dsimp only [β, ζ]
  have h :=
    DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax (l := l) (u := u) (n := n) (d_z := d_z) A V i j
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
    if hq : (i : ℕ) + 1 - l ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) + u then
      rw [decide_eq_true hq,
        decide_eq_true (show -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧
          (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) by omega)]
    else
      rw [decide_eq_false hq,
        decide_eq_false (fun hc => hq (by omega))]
  simp only [Matrix.of_apply, hiff, decide_eq_true_eq, getElem_fin_fin_apply,
    div_mul_eq_mul_div, ← Finset.sum_div]
  set lo : ℕ := (i : ℕ) + 1 - l
  set hi : ℕ := (i : ℕ) + u
  have hslice := Sum_IteIn_Ico.eq.SumGetSlice.fun A.exp[i] lo hi
  rw [← hslice]
  have hden :
    (∑ x : Fin n, if lo ≤ (x : ℕ) ∧ (x : ℕ) < hi then Real.exp (A i x) else 0) =
      ∑ k : Fin n, if ↑k ∈ Ico lo hi then A.exp[i][k] else 0 := by
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    exact ite_congr
      (propext (Set.mem_Ico (a := lo) (b := hi) (x := (k : ℕ))).symm)
      (fun _ => rfl) (fun _ => rfl)
  rw [hden]
  have hnum :
    (∑ k : Fin n,
      (if lo ≤ (k : ℕ) ∧ (k : ℕ) < hi then Real.exp (A i k) else 0) * V k j) =
      (A.exp[i][lo:hi] ᵥ* V[lo:hi]) j := by
    have hdot :
      (A.exp[i][lo:hi] ᵥ* V[lo:hi]) j =
        (fun k : Fin n => A.exp[i][k] * V k j)[lo:hi].sum := by
      simp only [vecMul, dotProduct, Function.sum, finsum_eq_sum_of_fintype,
        Function.getSliceFin, Matrix.getElem_apply, getElem_fin_fin_apply]
    rw [hdot, ← Sum_IteIn_Ico.eq.SumGetSlice.fun
      (fun k : Fin n => A.exp[i][k] * V k j) lo hi]
    refine Finset.sum_congr (M := ℝ) rfl fun k _ => ?_
    rw [ite_mul, MulZeroClass.zero_mul]
    simp only [Set.mem_Ico, getElem_fin_fin_apply, Matrix.getElem_apply, Matrix.exp, Exp.exp]
  rw [hnum]
  rfl


-- created on 2022-01-01
-- updated on 2026-12-06
