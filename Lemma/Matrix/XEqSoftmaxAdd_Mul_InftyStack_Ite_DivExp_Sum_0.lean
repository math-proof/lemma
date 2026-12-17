import Def.Data.Tensor.Defs.Part4
import Def.Type.Type
import Def.Tensor.Tensor
import Def.Function.Type
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.LinearAlgebra.Matrix.IsClose
import Initialize.Tactic.Attr.Basic
import Lemma.Fin.SumFilter.eq.Sum
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Matrix.DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Syntax.Data.List
import Syntax.LinearAlgebra.Matrix.Notation
open Matrix Hyperreal List Vector Fin
open scoped Matrix


private lemma slice_exp_sum_eq {l u n : ℕ}
-- given
  (A : ℝ ^ [n, n]) (i : Fin n) :
-- imply
  (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum =
    ∑ t ∈ Finset.univ.filter
      (fun t : Fin n => (t : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ))),
      A[i][t].exp := by
-- proof
  simp only [Set.mem_Ioo]
  have hstart : (relu (i + 1 - l) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
    unfold relu
    obtain h | h := le_total (i.val + 1) l
    ·
      have h0 : i.val + 1 - l = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero]
      apply max_eq_right
      omega
    ·
      have hnat : ((i.val + 1 - l : ℕ) : ℤ) = ((i.val : ℤ) + 1 - (l : ℤ)) := by
        rw [Nat.cast_sub h]
        norm_num
      rw [hnat]
      apply max_eq_left
      omega
  have hstop : ((n : ℤ) ⊓ ((i : ℤ) + (u : ℤ))) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
    rw [Nat.cast_min, Nat.cast_add]
  have hs : (⟨relu (i + 1 - l), ((n : ℤ) ⊓ ((i : ℤ) + (u : ℤ))), 1⟩ : Slice) =
      ⟨((i.val + 1 - l : ℕ) : ℤ), ((n ⊓ (i.val + u) : ℕ) : ℤ), 1⟩ := by
    rw [hstart, hstop]
  have hsumsl := congrArg (fun s : Slice => (Function.exp (Function.getSliceFin A[i] s)).sum) hs
  rw [hsumsl]
  rw [Function.sum, finsum_eq_sum_of_fintype]
  simp only [Function.exp, Exp.exp]
  have hlen : Slice.length (⟨((i.val + 1 - l : ℕ) : ℤ), ((n ⊓ (i.val + u) : ℕ) : ℤ), 1⟩ : Slice) n =
      n ⊓ (i.val + u) - (i.val + 1 - l) := by
    simp only [LengthSlice.eq.SubMin]
    simp
  have hfilter :
    Finset.univ.filter (fun t : Fin n => ((i : ℤ) - (l : ℤ) < (t : ℤ) ∧ (t : ℤ) < (i : ℤ) + (u : ℤ))) =
      Finset.univ.filter (fun t : Fin n => ((i.val : ℤ) < (t.val : ℤ) + (l : ℤ) ∧ (t.val : ℤ) < (i.val : ℤ) + (u : ℤ))) := by
    congr 1
    funext t
    apply propext
    constructor <;> intro h <;> omega
  rw [hfilter, SumFilter.eq.Sum i l u (fun t => A[i][t].exp)]
  apply Fintype.sum_equiv (finCongr hlen)
  intro x
  have hxlen : x.val < n ⊓ (i.val + u) - (i.val + 1 - l) := by
    simpa only [hlen] using x.isLt
  have hinf : n ⊓ (i.val + u) ⊓ n = n ⊓ (i.val + u) := by
    rw [inf_comm (a := n ⊓ (i.val + u)) (b := n), ← inf_assoc, inf_idem]
  have hx : x.val < n ⊓ (i.val + u) ⊓ n - (i.val + 1 - l) := by
    rwa [hinf]
  have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
    (m := n) (n := n ⊓ (i.val + u)) (j := (i.val + 1 - l))
    (i := (x : ℕ)) (α := ℝ) hx A[i]
  simp only [GetElem.getElem] at hslice ⊢
  rw [hslice]
  congr 1

/--
The band-masked softmax equals the window written back onto the full square.
Entry `(i, j)` is `A[i][j].exp` divided by the sum of `exp` along row `i`
from `relu(i + 1 - l)` to `min(n, i + u)`, when `j ∈ (i - l, i + u)`, and zero
outside that window. The torch and TensorFlow block layouts both scatter to
this matrix; only the row partition differs.
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    [i < n][j < n]
      if (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)) then
        A[i][j].exp / (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum
      else
        0 := by
-- proof
  intro i j
  have hl : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by
    rw [Nat.cast_sub (NeZero.pos l)]
    norm_num
  have hu : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1 := by
    rw [Nat.cast_sub (NeZero.pos u)]
    norm_num
  have hpred (k : Fin n) :
    (-((l - 1 : ℕ) : ℤ) ≤ (k : ℤ) - (i : ℤ) ∧ (k : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ)) ↔
      ((i : ℤ) - (l : ℤ) < (k : ℤ) ∧ (k : ℤ) < (i : ℤ) + (u : ℤ)) := by
    rw [hl, hu]
    constructor <;> intro hk <;> omega
  have hsum (s : Fin n → ℝ) :
    (∑ k : Fin n, if -((l - 1 : ℕ) : ℤ) ≤ (k : ℤ) - (i : ℤ) ∧ (k : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) then s k else 0) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin n => ((i : ℤ) - (l : ℤ) < (t : ℤ) ∧ (t : ℤ) < (i : ℤ) + (u : ℤ))), s t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    if hk : ((i : ℤ) - (l : ℤ) < (k : ℤ) ∧ (k : ℤ) < (i : ℤ) + (u : ℤ)) then
      rw [ite_eq_left ((hpred k).mpr hk), ite_eq_left hk]
    else
      rw [ite_eq_right (mt (hpred k).mp hk), ite_eq_right hk]
  have hVj :
    (Matrix.of fun (p : Fin n) (q : Fin 1) =>
      ((fun (p : Fin n) (_ : Fin 1) => if p = j then (1 : ℝ) else 0) p q : ℝ*)) j 0 = 1 := by
    simp
  have hVk (k : Fin n) (hk : k ≠ j) :
    (Matrix.of fun (p : Fin n) (q : Fin 1) =>
      ((fun (p : Fin n) (_ : Fin 1) => if p = j then (1 : ℝ) else 0) p q : ℝ*)) k 0 = 0 := by
    simp [hk]
  have hid :
    ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax i j =
      (((Matrix.of fun (p : Fin n) (q : Fin n) => (A p q : ℝ*)) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax * Matrix.of fun (p : Fin n) (q : Fin 1) =>
        ((fun (p : Fin n) (_ : Fin 1) => if p = j then (1 : ℝ) else 0) p q : ℝ*)) i 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [hVj, mul_one]
    ·
      intro k _ hk
      rw [hVk k hk, MulZeroClass.mul_zero]
    ·
      intro hj
      exact absurd (Finset.mem_univ j) hj
  have h := DotSoftmaxAdd_Mul_Infty.eq.Stack_DotSoftmax (l := l) (u := u) (n := n) (d_z := 1) A
    (fun (p : Fin n) (_ : Fin 1) => if p = j then (1 : ℝ) else 0) i 0
  refine (XEq.of.Eq hid).trans (h.trans (XEq.of.Eq ?_))
  simp only [decide_eq_true_eq, Matrix.of_apply, Set.mem_Ioo]
  simp only [GetElem.fin]
  simp only [GetElem.getElem]
  rw [Finset.sum_eq_single j]
  ·
    rw [show (if j = j then (1 : ℝ) else 0) = 1 by simp, mul_one]
    if hb : ((i : ℤ) - (l : ℤ) < (j : ℤ) ∧ (j : ℤ) < (i : ℤ) + (u : ℤ)) then
      have hnum :
        (if -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) then A[i][j].exp else 0) =
          A[i][j].exp := by
        exact ite_eq_left ((hpred j).mpr hb)
      have hslice := slice_exp_sum_eq (l := l) (u := u) A i
      simp only [Set.mem_Ioo, GetElem.fin] at hnum hslice
      simp only [GetElem.getElem] at hnum hslice
      rw [hnum, hsum (fun k => (A i k).exp), ite_eq_left hb, hslice]
      exact Filter.Germ.const_div _ _
    else
      have hnum :
        (if -((l - 1 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) then A[i][j].exp else 0) =
          0 := by
        exact ite_eq_right (mt (hpred j).mp hb)
      simp only [GetElem.fin] at hnum
      simp only [GetElem.getElem] at hnum
      rw [hnum, zero_div, ite_eq_right hb]
      rfl
  ·
    intro k _ hk
    rw [show (if k = j then (1 : ℝ) else 0) = 0 by simp [hk], MulZeroClass.mul_zero]
  ·
    intro hj
    exact absurd (Finset.mem_univ j) hj


-- created on 2026-12-15
