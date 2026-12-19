import Lemma.Matrix.Lt0SumExpGet
import Def.Data.Tensor.Defs.Part4
import Def.Type.Type
import Def.Tensor.Tensor
import Def.Function.Type
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.TypeStar
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.HDiv.Matrix.Matrix.Matrix
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.LinearAlgebra.Matrix.IsClose
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Initialize.Tactic.Attr.Basic
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyStack_Ite_DivExp_Sum_0
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice
import Notation.Transpose
import Mathlib.Tactic.Linarith
import Syntax.LinearAlgebra.Matrix.Notation
import Instance.Analysis.SpecialFunctions.Exponential
import Instance.Analysis.SpecialFunctions.Logarithm
import Instance.Data.Fin.Exp
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Instance.HSub.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
open Matrix Hyperreal List Vector Fin
open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma slice_congr {m : ℕ} {s t : Slice}
-- given
  (h : s = t) (x : Fin m → ℝ) (j : Fin (s.length m)) :
-- imply
  x.getSliceFin s j = x.getSliceFin t ⟨j.val, by simpa only [← h] using j.isLt⟩ := by
-- proof
  subst h
  rfl

/--
The upper-triangular band-masked softmax in compact block form, the `l = 1` case of the
general sliding-window attention block: each row attends to the columns \(i \le j < i+u\),
and entries outside the band are zero. The compact block normalizes the exponential slices
row-wise (the first rows use the full window, the last rows truncate at the right boundary
and zero-pad), and stacking the shifted blocks reassembles the masked softmax.
-/
@[path]
private lemma main
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (n - n ⊓ u + n ⊓ u = n) := ⟨Nat.sub_add_cancel inf_le_left⟩
  have : ∀ i : Fin (n ⊓ u), Fact (n ⊓ u - i + i = n ⊓ u) := fun i => ⟨Nat.sub_add_cancel (le_of_lt i.isLt)⟩
  have : ∀ i : Fin (n - n ⊓ u), Fact (Slice.length ⟨((i.val : ℕ) : ℤ), ((i.val : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ n = n ⊓ u) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((i.val : ℕ) : ℤ), ((i.val : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((i.val : ℕ) : ℤ), ((i.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (n ⊓ u), Fact (Slice.length ⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + (i.val : ℤ), ((n : ℕ) : ℤ), 1⟩ n = n ⊓ u - i.val) := by
    intro i
    refine ⟨?_⟩
    have hmin : n ⊓ u ≤ n := inf_le_left
    have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + (i.val : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((n - n ⊓ u + i.val : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
      congr 1
      rw [Nat.cast_add, Nat.cast_sub hmin]
    rw [hs, LengthSlice.eq.SubMin]
    have hi := i.isLt
    omega
  have : ∀ i : Fin (n ⊓ u), Fact (Slice.length ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val : ℕ) : ℤ), 1⟩ (n ⊓ u) = n ⊓ u - i.val) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((n ⊓ u - i.val : ℕ) : ℤ), 1⟩ := by
      congr 1
      exact (Int.natCast_sub (le_of_lt hi)).symm
    rw [hs, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (n - n ⊓ u), Fact (i + n ⊓ u + (n - i - n ⊓ u) = n) := fun i => ⟨by have hi := i.isLt; omega⟩
  have : ∀ i : Fin (n ⊓ u), Fact (n - n ⊓ u + i + (n ⊓ u - i) = n) := fun i => ⟨by have hi := i.isLt; have hmin : n ⊓ u ≤ n := inf_le_left; omega⟩
  let z : ℝ ^ [n, n ⊓ u] :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (A[i, i:i + n ⊓ u].exp : Fin (n ⊓ u) → ℝ))
      ([i < n ⊓ u] ((A[n - n ⊓ u + i, n - n ⊓ u + i:n].exp : Fin (n ⊓ u - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (n ⊓ u) → ℝ)) :
      ℝ ^ [n, n ⊓ u]) / (([i < n] A[i, i: n ⊓ (i + u)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < n - n ⊓ u] ((0 : Fin i → ℝ) ++ (z[i]'(by omega) : Fin (n ⊓ u) → ℝ) ++ (0 : Fin (n - i - n ⊓ u) → ℝ) : Fin n → ℝ))
      ([i < n ⊓ u] ((0 : Fin (n - n ⊓ u + i) → ℝ) ++ ((z[n - n ⊓ u + i]'(by omega))[:n ⊓ u - i] : Fin (n ⊓ u - i) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) := by
-- proof
  intro hF1 hF2 hF3 hF4 hF5 hF6 hF7 z i j
  have hmin_le_n : n ⊓ u ≤ n := inf_le_left
  have hmin_le_u : n ⊓ u ≤ u := inf_le_right
  have hz (r : Fin n) (c : Fin (n ⊓ u)) :
    z r c = (if h : r.val + c.val < n then Real.exp (A r ⟨r.val + c.val, h⟩) else 0) / A[r, r: n ⊓ (r + u)].exp.sum := by
    have div_get (M : ℝ ^ [n, n ⊓ u]) (v : Fin n → Fin 1 → ℝ) :
      (M / v) r c = M r c / v r 0 := rfl
    unfold z
    rw [div_get]
    have htr (v : Fin n → ℝ) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hmin_le_n)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    rw [htr]
    if hr : r.val < n - n ⊓ u then
      rw [dite_eq_left hr]
      have hlt : r.val + c.val < n := by have hc := c.isLt; omega
      rw [dite_eq_left hlt]
      congr 1
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF3 ⟨r, hr⟩).out)]
      simp only [Fin.cast]
      have hs : (⟨↑↑r, ↑↑r + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
          ⟨((r.val : ℕ) : ℤ), ((r.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
        congr 1
      simp only [Function.exp, Exp.exp]
      rw [slice_congr hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      congr 1
    else
      rw [dite_eq_right hr]
      congr 1
      have hle : n - n ⊓ u ≤ r.val := Nat.le_of_not_gt hr
      let k : Fin (n ⊓ u) := ⟨r.val - (n - n ⊓ u), by omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF2 k).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      simp only [Pi.zero_apply]
      if hc : (r : ℕ) + (c : ℕ) < n then
        have hcond : (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hF4 k).out)]
        simp only [Fin.cast]
        simp only [Function.exp, Exp.exp]
        have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((r.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((n - n ⊓ u + (r.val - (n - n ⊓ u)) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hmin_le_n]
        rw [slice_congr hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        congr 1
        simp only [GetElem.getElem]
        have hrow : (⟨n - n ⊓ u + (r.val - (n - n ⊓ u)), by omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          omega
        rw [hrow]
        apply congrArg (fun q => A r q)
        apply Fin.ext
        simp
        omega
      else
        have hcond : ¬ (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_right hcond, dite_eq_right hc]
  have hband := Matrix.XEqSoftmaxAdd_Mul_InftyStack_Ite_DivExp_Sum_0 (l := 1) (u := u) A
  refine (hband i j).trans (XEq.of.Eq ?_)
  simp only [Matrix.of_apply, Set.mem_Ioo]
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hmin_le_n)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
    finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  have hrelu :
    relu (((↑i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) = ((↑i : ℕ) : ℤ) := by
    have hx : (((↑i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)) = ((↑i : ℕ) : ℤ) := by
      norm_num
    rw [hx]
    unfold relu
    apply max_eq_left
    omega
  have hsliceRelu :
    (⟨relu (((↑i : ℕ) : ℤ) + 1 - ((1 : ℕ) : ℤ)),
        ((n : ℕ) : ℤ) ⊓ (((↑i : ℕ) : ℤ) + ((u : ℕ) : ℤ)), 1⟩ : Slice) =
      (⟨((↑i : ℕ) : ℤ),
        ((n : ℕ) : ℤ) ⊓ (((↑i : ℕ) : ℤ) + ((u : ℕ) : ℤ)), 1⟩ : Slice) := by
    congr 1
  rw [hsliceRelu]
  have hmin_eq_of_lt (hi : i.val < n - n ⊓ u) : n ⊓ u = u := by
    have hlt : n ⊓ u < n := by omega
    obtain hle | hle := Nat.le_total u n
    ·
      exact inf_eq_right.mpr hle
    ·
      have hmn : n ⊓ u = n := inf_eq_left.mpr hle
      omega
  if hb : i.val ≤ j.val ∧ j.val < i.val + u then
    have hbI : (((↑i : ℕ) : ℤ) - ((1 : ℕ) : ℤ) < ((↑j : ℕ) : ℤ) ∧
      ((↑j : ℕ) : ℤ) < ((↑i : ℕ) : ℤ) + ((u : ℕ) : ℤ)) := by omega
    rw [ite_eq_left hbI]
    if hi : i.val < n - n ⊓ u then
      have hmin_eq := hmin_eq_of_lt hi
      rw [dite_eq_left hi]
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF6 ⟨i, hi⟩).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      simp only [Pi.zero_apply]
      rw [dite_eq_left (show j.val < i.val + n ⊓ u by omega)]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      simp only [Fin.val_cast, Pi.zero_apply]
      rw [dite_eq_right (show ¬ j.val < i.val by omega)]
      simp only [GetElem.getElem]
      rw [hz]
      simp only [Fin.val_mk]
      rw [dite_eq_left (show i.val + (j.val - i.val) < n by omega)]
      simp only [GetElem.getElem]
      have hrow : (⟨(i : ℕ), by omega⟩ : Fin n) = i := by
        apply Fin.ext
        rfl
      have hcol : (⟨(i : ℕ) + ((j : ℕ) - (i : ℕ)), by omega⟩ : Fin n) = j := by
        apply Fin.ext
        change i.val + (j.val - i.val) = j.val
        have := hb.1
        omega
      simp only [hrow, hcol]
      exact (Filter.Germ.const_div (M := ℝ) _ _).symm
    else
      rw [dite_eq_right hi]
      have hle : n - n ⊓ u ≤ i.val := Nat.le_of_not_gt hi
      let k : Fin (n ⊓ u) := ⟨i.val - (n - n ⊓ u), by omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF7 k).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      simp only [Fin.val_cast, Pi.zero_apply]
      rw [dite_eq_right (show ¬ j.val < n - n ⊓ u + (i.val - (n - n ⊓ u)) by have := hb.1; omega)]
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF5 k).out)]
      simp only [Fin.cast]
      have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val - (n - n ⊓ u) : ℕ) : ℤ), 1⟩ : Slice) =
          ⟨((0 : ℕ) : ℤ), ((n ⊓ u - (i.val - (n - n ⊓ u)) : ℕ) : ℤ), 1⟩ := by
        congr 1
        exact (Int.natCast_sub (by have hi2 := i.isLt; omega)).symm
      rw [slice_congr hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
      rw [hz]
      simp only [Fin.val_mk]
      have hri : n - n ⊓ u + (i.val - (n - n ⊓ u)) = i.val := by
        have hi2 := i.isLt
        omega
      simp only [hri]
      rw [dite_eq_left (show i.val + (0 + (j.val - i.val)) < n by have := j.isLt; omega)]
      simp only [GetElem.getElem]
      have hrow : (⟨(i : ℕ), by omega⟩ : Fin n) = i := by
        apply Fin.ext
        simp
      have hcol : (⟨(i : ℕ) + (0 + ((j : ℕ) - (i : ℕ))), by omega⟩ : Fin n) = j := by
        apply Fin.ext
        change i.val + (0 + (j.val - i.val)) = j.val
        have := hb.1
        omega
      have hsl : (⟨((n - n ⊓ u + (i.val - (n - n ⊓ u)) : ℕ) : ℤ),
            ((n : ℕ) : ℤ) ⊓ (((n - n ⊓ u + (i.val - (n - n ⊓ u)) : ℕ) : ℤ) + ((u : ℕ) : ℤ)), 1⟩ : Slice) =
          ⟨((i.val : ℕ) : ℤ), ((n : ℕ) : ℤ) ⊓ (((i.val : ℕ) : ℤ) + ((u : ℕ) : ℤ)), 1⟩ := by
        congr 1
        ·
          exact congrArg (fun m : ℕ => (m : ℤ)) hri
        ·
          congr 1
          exact congrArg (fun m : ℕ => (m : ℤ) + (u : ℤ)) hri
      rw [hsl, hcol, hrow]
      exact (Filter.Germ.const_div (M := ℝ) _ _).symm
  else
    have hbI : ¬ (((↑i : ℕ) : ℤ) - ((1 : ℕ) : ℤ) < ((↑j : ℕ) : ℤ) ∧
      ((↑j : ℕ) : ℤ) < ((↑i : ℕ) : ℤ) + ((u : ℕ) : ℤ)) := by omega
    rw [ite_eq_right hbI]
    if hi : i.val < n - n ⊓ u then
      have hmin_eq := hmin_eq_of_lt hi
      rw [dite_eq_left hi]
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF6 ⟨i, hi⟩).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      simp only [Pi.zero_apply]
      if hj : j.val < i.val then
        rw [dite_eq_left (show j.val < i.val + n ⊓ u by omega)]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        simp only [Fin.val_cast, Pi.zero_apply]
        rw [dite_eq_left hj]
        simp
      else
        rw [dite_eq_right (show ¬ j.val < i.val + n ⊓ u by
          intro h
          exact hb ⟨Nat.le_of_not_gt hj, by omega⟩)]
        simp
    else
      rw [dite_eq_right hi]
      have hle : n - n ⊓ u ≤ i.val := Nat.le_of_not_gt hi
      let k : Fin (n ⊓ u) := ⟨i.val - (n - n ⊓ u), by omega⟩
      have hji : j.val < i.val := by
        by_contra h
        exact hb ⟨Nat.le_of_not_gt h, by have := j.isLt; omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF7 k).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      simp only [Fin.val_cast, Pi.zero_apply]
      rw [dite_eq_left (show j.val < n - n ⊓ u + (i.val - (n - n ⊓ u)) by omega)]
      simp

set_option maxHeartbeats 800000


/-- Upper-band softmax reassembled from the compact log-domain block.

Each row of `z` is the in-band window of `A`, truncated at the right edge on the last rows and padded with `0`, minus the log of that window's exp-sum. The softmax equals that block after `exp`, with zeros outside the band. Width `n ⊓ u` is the Python width `u` when `u ≤ n`. This is the log-domain form of the [exp-domain block](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append). -/

@[path]
private lemma upper_triangle
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (n - n ⊓ u + n ⊓ u = n) := ⟨Nat.sub_add_cancel inf_le_left⟩
  have : ∀ i : Fin (n ⊓ u), Fact (n ⊓ u - i + i = n ⊓ u) := fun i => ⟨Nat.sub_add_cancel (le_of_lt i.isLt)⟩
  have : ∀ i : Fin (n - n ⊓ u), Fact (Slice.length ⟨((i.val : ℕ) : ℤ), ((i.val : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ n = n ⊓ u) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((i.val : ℕ) : ℤ), ((i.val : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((i.val : ℕ) : ℤ), ((i.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (n ⊓ u), Fact (Slice.length ⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + (i.val : ℤ), ((n : ℕ) : ℤ), 1⟩ n = n ⊓ u - i.val) := by
    intro i
    refine ⟨?_⟩
    have hmin : n ⊓ u ≤ n := inf_le_left
    have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + (i.val : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((n - n ⊓ u + i.val : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
      congr 1
      rw [Nat.cast_add, Nat.cast_sub hmin]
    rw [hs, LengthSlice.eq.SubMin]
    have hi := i.isLt
    omega
  have : ∀ i : Fin (n ⊓ u), Fact (Slice.length ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val : ℕ) : ℤ), 1⟩ (n ⊓ u) = n ⊓ u - i.val) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((n ⊓ u - i.val : ℕ) : ℤ), 1⟩ := by
      congr 1
      exact (Int.natCast_sub (le_of_lt hi)).symm
    rw [hs, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (n - n ⊓ u), Fact (i + n ⊓ u + (n - i - n ⊓ u) = n) := fun i => ⟨by have hi := i.isLt; omega⟩
  have : ∀ i : Fin (n ⊓ u), Fact (n - n ⊓ u + i + (n ⊓ u - i) = n) := fun i => ⟨by have hi := i.isLt; have hmin : n ⊓ u ≤ n := inf_le_left; omega⟩
  let z : ℝ ^ [n, n ⊓ u] :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (A[i, i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ))
      ([i < n ⊓ u] ((A[n - n ⊓ u + i, n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (n ⊓ u) → ℝ)) :
      ℝ ^ [n, n ⊓ u]) - (([i < n]
        (A[i, i:n ⊓ (i + u)].exp.sum.log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < n - n ⊓ u] ((0 : Fin i → ℝ) ++ ((z[i]'(by omega)).exp : Fin (n ⊓ u) → ℝ) ++ (0 : Fin (n - i - n ⊓ u) → ℝ) : Fin n → ℝ))
      ([i < n ⊓ u] ((0 : Fin (n - n ⊓ u + i) → ℝ) ++ ((z[n - n ⊓ u + i]'(by omega))[:n ⊓ u - i].exp : Fin (n ⊓ u - i) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) := by
-- proof
  intro hF1 hF2 hF3 hF4 hF5 _ hF7 z
  have hmin_le_n : n ⊓ u ≤ n := inf_le_left
  let zD : ℝ ^ [n, n ⊓ u] :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (A[i, i:i + n ⊓ u].exp : Fin (n ⊓ u) → ℝ))
      ([i < n ⊓ u] ((A[n - n ⊓ u + i, n - n ⊓ u + i:n].exp : Fin (n ⊓ u - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (n ⊓ u) → ℝ)) :
      ℝ ^ [n, n ⊓ u]) / (([i < n] A[i, i: n ⊓ (i + u)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  have hz (r : Fin n) (c : Fin (n ⊓ u)) :
    z r c =
      (if h : r.val + c.val < n then A r ⟨r.val + c.val, h⟩ else 0) - A[r, r: n ⊓ (r + u)].exp.sum.log := by
    have sub_get (M : ℝ ^ [n, n ⊓ u]) (v : Fin n → Fin 1 → ℝ) :
      (M - v) r c = M r c - v r 0 := rfl
    unfold z
    rw [sub_get]
    have htr (v : Fin n → ℝ) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hF1.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    rw [htr]
    if hr : r.val < n - n ⊓ u then
      rw [dite_eq_left hr]
      have hlt : r.val + c.val < n := by have hc := c.isLt; omega
      rw [dite_eq_left hlt]
      congr 1
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF3 ⟨r, hr⟩).out)]
      simp only [Fin.cast]
      have hs : (⟨↑↑r, ↑↑r + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
          ⟨((r.val : ℕ) : ℤ), ((r.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [slice_congr hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
    else
      rw [dite_eq_right hr]
      congr 1
      have hle : n - n ⊓ u ≤ r.val := Nat.le_of_not_gt hr
      let k : Fin (n ⊓ u) := ⟨r.val - (n - n ⊓ u), by omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF2 k).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      simp only [Pi.zero_apply]
      if hc : (r : ℕ) + (c : ℕ) < n then
        have hcond : (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hF4 k).out)]
        simp only [Fin.cast]
        have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((r.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((n - n ⊓ u + (r.val - (n - n ⊓ u)) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hmin_le_n]
        rw [slice_congr hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        simp only [GetElem.getElem]
        have hrow : (⟨n - n ⊓ u + (r.val - (n - n ⊓ u)), by omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          omega
        rw [hrow]
        apply congrArg (fun q => A r q)
        apply Fin.ext
        simp
        omega
      else
        have hcond : ¬ (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_right hcond, dite_eq_right hc]
  have hzD (r : Fin n) (c : Fin (n ⊓ u)) :
    zD r c =
      (if h : r.val + c.val < n then Real.exp (A r ⟨r.val + c.val, h⟩) else 0) / A[r, r: n ⊓ (r + u)].exp.sum := by
    have div_get (M : ℝ ^ [n, n ⊓ u]) (v : Fin n → Fin 1 → ℝ) :
      (M / v) r c = M r c / v r 0 := rfl
    unfold zD
    rw [div_get]
    have htr (v : Fin n → ℝ) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hF1.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    rw [htr]
    if hr : r.val < n - n ⊓ u then
      rw [dite_eq_left hr]
      have hlt : r.val + c.val < n := by have hc := c.isLt; omega
      rw [dite_eq_left hlt]
      congr 1
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF3 ⟨r, hr⟩).out)]
      simp only [Fin.cast]
      have hs : (⟨↑↑r, ↑↑r + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
          ⟨((r.val : ℕ) : ℤ), ((r.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
        congr 1
      simp only [Function.exp, Exp.exp]
      rw [slice_congr hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      congr 1
    else
      rw [dite_eq_right hr]
      congr 1
      have hle : n - n ⊓ u ≤ r.val := Nat.le_of_not_gt hr
      let k : Fin (n ⊓ u) := ⟨r.val - (n - n ⊓ u), by omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF2 k).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      simp only [Pi.zero_apply]
      if hc : (r : ℕ) + (c : ℕ) < n then
        have hcond : (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hF4 k).out)]
        simp only [Fin.cast]
        simp only [Function.exp, Exp.exp]
        have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((r.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((n - n ⊓ u + (r.val - (n - n ⊓ u)) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hmin_le_n]
        rw [slice_congr hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        congr 1
        simp only [GetElem.getElem]
        have hrow : (⟨n - n ⊓ u + (r.val - (n - n ⊓ u)), by omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          omega
        rw [hrow]
        apply congrArg (fun q => A r q)
        apply Fin.ext
        simp
        omega
      else
        have hcond : ¬ (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_right hcond, dite_eq_right hc]
  have hrow (r : Fin n) (c : Fin (n ⊓ u)) (hc : r.val + c.val < n) :
    Real.exp (z r c) = zD r c := by
    rw [hz r c, hzD r c, dite_eq_left hc, dite_eq_left hc]
    have hpos := Matrix.Lt0SumExpGet (l := 1) (u := u) A r
    rw [show relu ((r : ℤ) + 1 - ((1 : ℕ) : ℤ)) = (r : ℤ) by unfold relu; omega] at hpos
    rw [Real.exp_sub, Real.exp_log hpos]
  convert XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append (u := u) (n := n) A
  ·
    next x =>
    funext c
    have hx : (x : ℕ) < n - n ⊓ u := x.isLt
    have hr : (x : ℕ) < n := by omega
    let r : Fin n := ⟨x, hr⟩
    have hc : (r : ℕ) + (c : ℕ) < n := by
      have hsum : (x : ℕ) + (c : ℕ) < n - n ⊓ u + n ⊓ u := Nat.add_lt_add hx c.isLt
      rw [hF1.out] at hsum
      simpa [r] using hsum
    have hget : z[x] c = z r c := by
      simp only [GetElem.getElem]
      congr 1
    have hgetD : zD[x] c = zD r c := by
      simp only [GetElem.getElem]
      congr 1
    simp only [Function.exp, Exp.exp]
    rw [hget, hrow r c hc, ← hgetD]
  ·
    next x =>
    funext c
    have hx : (x : ℕ) < n ⊓ u := x.isLt
    have hr : n - n ⊓ u + (x : ℕ) < n := by omega
    let r : Fin n := ⟨n - n ⊓ u + x, hr⟩
    have hlt : (c : ℕ) < n ⊓ u - (x : ℕ) := lt_of_lt_of_eq c.isLt (hF5 x).out
    let col : Fin (n ⊓ u) := ⟨c.val, lt_of_lt_of_le hlt (Nat.sub_le _ _)⟩
    have hc : (r : ℕ) + (col : ℕ) < n := by
      have hsum : n - n ⊓ u + (x : ℕ) + (c : ℕ) < n - n ⊓ u + (x : ℕ) + (n ⊓ u - (x : ℕ)) :=
        Nat.add_lt_add_left hlt _
      rw [(hF7 x).out] at hsum
      simpa [r, col] using hsum
    have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - (x.val : ℤ), 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((n ⊓ u - x.val : ℕ) : ℤ), 1⟩ := by
      congr 1
      exact (Int.natCast_sub (le_of_lt hx)).symm
    have hslice : z[n - n ⊓ u + x].getSliceFin ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - (x.val : ℤ), 1⟩ c = z r col := by
      rw [slice_congr hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
      congr 1
      exact Fin.ext (by simp [col])
    have hsliceD : zD[n - n ⊓ u + x].getSliceFin ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - (x.val : ℤ), 1⟩ c = zD r col := by
      rw [slice_congr hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
      congr 1
      exact Fin.ext (by simp [col])
    simp only [Function.exp, Exp.exp]
    rw [hslice, hrow r col hc, ← hsliceD]

lemma Tensor.UpperTriangle.slice_zero {b n : ℕ}
-- given
  (x : Fin n → α)
  (j : Fin (Slice.length ⟨0, (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨0, (b : ℤ), 1⟩ j = x ⟨0 + j.val, by have hj := j.isLt; change j.val < Slice.length ⟨((0 : ℕ) : ℤ), (b : ℤ), 1⟩ n at hj; simp only [LengthSlice.eq.SubMin] at hj; omega⟩ :=
-- proof
  Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := b) x j


/-- The TensorFlow partition keeps the last full window in the first stack.
Each remaining row is padded on the right before normalization. -/
@[path]
private lemma tf
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (n - (u ⊓ n - 1) + (u ⊓ n - 1) = n) := ⟨by omega⟩
  have : ∀ i : Fin (n - (u ⊓ n - 1)), Fact (Slice.length ⟨i.val, ↑(i.val + u ⊓ n), 1⟩ n = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨↑(n - (u ⊓ n - 1) + i.val), n, 1⟩ n = u ⊓ n - 1 - i.val) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (u ⊓ n - 1 - i.val + (i.val + 1) = u ⊓ n) := fun i => ⟨by omega⟩
  have : ∀ i : Fin (n - (u ⊓ n - 1)), Fact (i.val + u ⊓ n + (n - i.val - u ⊓ n) = n) := fun i => ⟨by omega⟩
  have : ∀ i : Fin (u ⊓ n - 1), Fact (n - (u ⊓ n - 1) + i.val + (u ⊓ n - 1 - i.val) = n) := fun i => ⟨by omega⟩
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨(0 : ℕ), ↑(u ⊓ n - 1 - i.val), 1⟩ (u ⊓ n) = u ⊓ n - 1 - i.val) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    omega
  let z : ℝ ^ [n, u ⊓ n] :=
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] (A[i, i:(i + u ⊓ n : ℕ)].exp : Fin (u ⊓ n) → ℝ))
      ([i < u ⊓ n - 1] ((A[n - (u ⊓ n - 1) + i, (n - (u ⊓ n - 1) + i : ℕ):n].exp : Fin (u ⊓ n - 1 - i) → ℝ) ++ (0 : Fin (i + 1) → ℝ) : Fin (u ⊓ n) → ℝ)) : ℝ ^ [n, u ⊓ n]) / (([i < n] A[i, i:n ⊓ (i + u)].exp.sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < n - (u ⊓ n - 1)] ((0 : Fin i → ℝ) ++ (z[i]'(by omega) : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([i < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - i : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) := by
-- proof
  intro _ _ _ _ _ _ _ z i j
  have hrows : n - (u ⊓ n - 1) + (u ⊓ n - 1) = n := by omega
  have hz (r : Fin n) (c : Fin (u ⊓ n)) (hc : r.val + c.val < n) :
    z r c = Real.exp (A r ⟨r.val + c.val, hc⟩) / A[r, r:n ⊓ (r + u)].exp.sum := by
    have div_get (M : ℝ ^ [n, u ⊓ n]) (v : Fin n → ℝ) :
      (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
    unfold z
    rw [div_get, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    congr 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, Function.exp, Vector.GetGet_Slice.eq.Get_Add.fun, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try omega
    all_goals
      try rfl
    all_goals
      rw [Vector.GetCast.eq.Get.of.Eq.fun (n' := _) (by rw [LengthSlice.eq.SubMin]; omega)]
      simp only [Function.exp, Vector.GetGet_Slice.eq.Get_Add.fun]
      rfl
  refine (XEqSoftmaxAdd_Mul_InftyStack_Ite_DivExp_Sum_0 (l := 1) (u := u) A i j).trans (XEq.of.Eq ?_)
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
    finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, Set.mem_Ioo]
  have hs : relu ((i : ℤ) + 1 - (1 : ℕ)) = (i : ℤ) := by simp [relu]
  rw [hs]
  split_ifs <;> try omega
  all_goals
    simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast]; omega)
      [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, GetElem.getElem]
  all_goals
    (try split_ifs) <;> try omega
  all_goals
    try rw [Hyperreal.coe_zero]
  all_goals
    try rw [Tensor.UpperTriangle.slice_zero]
  all_goals try rw [Vector.GetCast.eq.Get.of.Eq.fun]
  all_goals try simp only [Fin.cast_mk]
  all_goals try rw [Tensor.UpperTriangle.slice_zero]
  all_goals try simp only [Nat.zero_add]
  case neg.h =>
    erw [LengthSlice.eq.SubMin]
    simp only [Nat.sub_zero]
    omega
  all_goals
    rw [hz _ _ (by simp; omega), Hyperreal.coe_div]
    congr 4
    apply Fin.ext
    simp
    omega

/-- The upper triangular log block pads the unused tail of each truncated
window with zero. Only the valid prefix is exponentiated. -/
@[path]
private lemma upper_triangle_tf
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (n - (u ⊓ n - 1) + (u ⊓ n - 1) = n) := ⟨by omega⟩
  have : ∀ i : Fin (n - (u ⊓ n - 1)), Fact (Slice.length ⟨i.val, ↑(i.val + u ⊓ n), 1⟩ n = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨↑(n - (u ⊓ n - 1) + i.val), n, 1⟩ n = u ⊓ n - 1 - i.val) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (u ⊓ n - 1 - i.val + (i.val + 1) = u ⊓ n) := fun i => ⟨by omega⟩
  have : ∀ i : Fin (n - (u ⊓ n - 1)), Fact (i.val + u ⊓ n + (n - i.val - u ⊓ n) = n) := fun i => ⟨by omega⟩
  have : ∀ i : Fin (u ⊓ n - 1), Fact (n - (u ⊓ n - 1) + i.val + (u ⊓ n - 1 - i.val) = n) := fun i => ⟨by omega⟩
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨(0 : ℕ), ↑(u ⊓ n - 1 - i.val), 1⟩ (u ⊓ n) = u ⊓ n - 1 - i.val) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    omega
  let z : ℝ ^ [n, u ⊓ n] :=
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] (A[i, i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ))
      ([i < u ⊓ n - 1] ((A[n - (u ⊓ n - 1) + i, (n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → ℝ) ++ (0 : Fin (i + 1) → ℝ) : Fin (u ⊓ n) → ℝ)) : ℝ ^ [n, u ⊓ n]) - (([i < n] (Real.log A[i, i:n ⊓ (i + u)].exp.sum : ℝ) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < n - (u ⊓ n - 1)] ((0 : Fin i → ℝ) ++ ((z[i]'(by omega)).exp : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([i < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - i : ℕ)].exp : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) := by
-- proof
  intro _ _ _ _ _ _ _ z i j
  let D : ℝ ^ [n, u ⊓ n] :=
    (Matrix.vstack
      ([t < n - (u ⊓ n - 1)] (A[t, t:(t + u ⊓ n : ℕ)].exp : Fin (u ⊓ n) → ℝ))
      ([t < u ⊓ n - 1] ((A[n - (u ⊓ n - 1) + t, (n - (u ⊓ n - 1) + t : ℕ):n].exp : Fin (u ⊓ n - 1 - t) → ℝ) ++ (0 : Fin (t + 1) → ℝ) : Fin (u ⊓ n) → ℝ)) : ℝ ^ [n, u ⊓ n]) / (([t < n] A[t, t:n ⊓ (t + u)].exp.sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  have hd :
    ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
      ↑(Matrix.vstack
        ([t < n - (u ⊓ n - 1)] ((0 : Fin t → ℝ) ++ (D[t]'(by omega) : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - t - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([t < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + t) → ℝ) ++ ((D[n - (u ⊓ n - 1) + t]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - t : ℕ)] : Fin (u ⊓ n - 1 - t) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) :=
    XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append.tf (u := u) A
  have hrows : n - (u ⊓ n - 1) + (u ⊓ n - 1) = n := by omega
  have hz (r : Fin n) (c : Fin (u ⊓ n)) (hc : r.val + c.val < n) :
    D r c = Real.exp (z r c) := by
    have hp : 0 < A[r, r:n ⊓ (r + u)].exp.sum := by
      rw [Function.sum, finsum_eq_sum_of_fintype]
      refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
      rw [Finset.univ_nonempty_iff]
      refine ⟨⟨0, ?_⟩⟩
      rw [← Nat.cast_add, ← Nat.cast_min, LengthSlice.eq.SubMin]
      omega
    have div_get (M : ℝ ^ [n, u ⊓ n]) (v : Fin n → ℝ) :
      (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
    have he (x : ℝ) : Real.exp x / A[r, r:n ⊓ (r + u)].exp.sum =
        Real.exp (x - Real.log A[r, r:n ⊓ (r + u)].exp.sum) := by
      rw [Real.exp_sub, Real.exp_log hp]
    have sub_get (M : ℝ ^ [n, u ⊓ n]) (v : Fin n → Fin 1 → ℝ) :
      (M - v) r c = M r c - v r 0 := rfl
    have htr (v : Fin n → ℝ) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
    unfold D z
    rw [div_get, sub_get, htr]
    simp only [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, Function.exp, Vector.GetGet_Slice.eq.Get_Add.fun, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try omega
    all_goals
      try exact he _
  refine (hd i j).trans (XEq.of.Eq ?_)
  simp only [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
    finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  split_ifs
  all_goals
    simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast]; omega)
      [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, GetElem.getElem, Function.exp]
  all_goals
    (try split_ifs) <;> try omega
  all_goals try rw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
  all_goals try simp only [Fin.cast_mk]
  all_goals try simp only [Tensor.UpperTriangle.slice_zero, Nat.zero_add]
  all_goals try (erw [LengthSlice.eq.SubMin]; simp only [Nat.sub_zero]; omega)
  all_goals try simp only [Function.exp, Tensor.UpperTriangle.slice_zero, Nat.zero_add]
  all_goals
    exact hz _ _ (by simp; omega)


-- created on 2022-01-02
-- updated on 2026-12-19
