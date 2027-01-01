import Lemma.Matrix.BandPart_0.eq.TriuTril
import Lemma.Matrix.Lt0SumExpGet
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.Coe.FunctionFin.FunctionFin
import Instance.Coe.FunctionFin_Function.Matrix_Fin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.Transpose.Matrix.Matrix
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyDivBandPartExp
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetGet_Slice0.eq.Get
import Lemma.Vector.GetSliceFin
import Instance.HSub.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Lemma.Matrix.GetSliceFin.eq.Add_GetSliceFinGet.Ge_0.Eq_Val
import Lemma.Matrix.VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength
open Matrix Hyperreal List Vector Fin
open scoped Matrix Transpose
set_option maxHeartbeats 800000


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
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ ^ (n × n ⊓ u) :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (A[i, i:i + n ⊓ u].exp : Fin (n ⊓ u) → ℝ))
      ([i < n ⊓ u] ((A[n - n ⊓ u + i, n - n ⊓ u + i:n].exp : Fin (n ⊓ u - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (n ⊓ u) → ℝ)) :
      ℝ ^ (n × n ⊓ u)) / (([i < n] A[i, i: n ⊓ (i + u)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < n - n ⊓ u] ((0 : Fin i → ℝ) ++ (z[i]'(by omega) : Fin (n ⊓ u) → ℝ) ++ (0 : Fin (n - i - n ⊓ u) → ℝ) : Fin n → ℝ))
      ([i < n ⊓ u] ((0 : Fin (n - n ⊓ u + i) → ℝ) ++ ((z[n - n ⊓ u + i]'(by omega))[:n ⊓ u - i] : Fin (n ⊓ u - i) → ℝ) : Fin n → ℝ)) :
      ℝ ^ (n × n)) := by
-- proof
  intro hF1 hF2 hF3 hF4 hF5 hF6 hF7 z i j
  have hmin_le_n : n ⊓ u ≤ n := inf_le_left
  have hmin_le_u : n ⊓ u ≤ u := inf_le_right
  have hz (r : Fin n) (c : Fin (n ⊓ u)) :
    z r c = (if h : r.val + c.val < n then Real.exp (A r ⟨r.val + c.val, h⟩) else 0) / A[r, r: n ⊓ (r + u)].exp.sum := by
    have div_get (M : ℝ ^ (n × n ⊓ u)) (v : Fin n → Fin 1 → ℝ) :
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
      rw [GetSliceFin hs]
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
        rw [GetSliceFin hs]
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
  rw [← BandPart_0.eq.TriuTril (𝟙[n, n] : ℝ* ^ (n × n))]
  have hband := XEqSoftmaxAdd_Mul_InftyDivBandPartExp (l := 0) (u := u - 1) A
  have hbr :
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) =
      ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part 0 (u - 1)) * ∞) := by
    ext i j
    change (A : ℝ* ^ (n × n)) i j + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞ =
      (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part 0 (u - 1)) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  rw [← hbr] at hband
  refine (hband i j).trans (XEq.of.Eq ?_)
  have hite :
    Div.div (((A.exp.tril (u - 1 : ℕ)).triu) i j)
      (Function.sum (Function.exp (Function.getSliceFin A[i]
        ⟨↑((i : ℕ) - 0), ↑(n ⊓ ((i : ℕ) + (u - 1) + 1)), 1⟩))) =
      if (j : ℤ) ∈ Set.Ioo ((i : ℤ) - ((1 : ℕ) : ℤ)) ((i : ℤ) + (u : ℤ)) then
        A[i][j].exp / A[i, (i + 1 - 1 : ℕ): n ⊓ (i + u)].exp.sum
      else
        0 := by
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
    rw [← BandPart_0.eq.TriuTril A.exp]
    simp only [BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply, Matrix.exp, Exp.exp]
    have hband :
      (-((0 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
        ((1 : ℕ) : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((0 : ℕ) : ℤ)) ↔
        (j : ℤ) ∈ Set.Ioo ((i : ℤ) - ((1 : ℕ) : ℤ)) ((i : ℤ) + (u : ℤ)) := by
      simp only [Set.mem_Ioo]
      constructor <;> intro h <;> omega
    have hstart : (i : ℕ) - 0 = i + 1 - 1 := by omega
    have hstop : n ⊓ ((i : ℕ) + (u - 1) + 1) = n ⊓ ((i : ℕ) + u) := by omega
    have hcast : ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) = (n : ℤ) ⊓ ((i : ℤ) + (u : ℤ)) := by
      rw [Nat.cast_min, Nat.cast_add]
    if hmem :
      -((0 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
        ((1 : ℕ) : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((0 : ℕ) : ℤ) then
      rw [ite_eq_left hmem, ite_eq_left (hband.mp hmem), hstart, hstop]
      simp only [Function.sum, finsum_eq_sum_of_fintype, Function.exp, Function.getSliceFin,
        Exp.exp, GetElem.getElem]
      rw [hcast]
      rfl
    else
      rw [ite_eq_right hmem, ite_eq_right (mt hband.mpr hmem)]
      exact zero_div _
  simp only [HDiv.hDiv, Matrix.of_apply, Transpose.transpose, Function.transpose]
  rw [BandPart_0.eq.TriuTril A.exp, hite]
  simp only [Set.mem_Ioo]
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hmin_le_n)]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
    finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  rw [show (i + 1 - 1 : ℕ) = i.val by omega]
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
      rw [GetSliceFin hs]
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
      else
        rw [dite_eq_right (show ¬ j.val < i.val + n ⊓ u by
          intro h
          exact hb ⟨Nat.le_of_not_gt hj, by omega⟩)]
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

/-- The TensorFlow partition keeps the last full window in the first stack.
Each remaining row is padded on the right before normalization. -/
@[path]
private lemma tf
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ ^ (n × u ⊓ n) :=
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] (A[i, i:(i + u ⊓ n : ℕ)].exp : Fin (u ⊓ n) → ℝ))
      ([i < u ⊓ n - 1] ((A[n - (u ⊓ n - 1) + i, (n - (u ⊓ n - 1) + i : ℕ):n].exp : Fin (u ⊓ n - 1 - i) → ℝ) ++ (0 : Fin (i + 1) → ℝ) : Fin (u ⊓ n) → ℝ)) : ℝ ^ (n × u ⊓ n)) / (([i < n] A[i, i:n ⊓ (i + u)].exp.sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < n - (u ⊓ n - 1)] ((0 : Fin i → ℝ) ++ (z[i]'(by omega) : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([i < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - i : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
      ℝ ^ (n × n)) := by
-- proof
  intro _ _ _ _ _ _ _ z i j
  have hrows : n - (u ⊓ n - 1) + (u ⊓ n - 1) = n := by omega
  have hz (r : Fin n) (c : Fin (u ⊓ n)) (hc : r.val + c.val < n) :
    z r c = Real.exp (A r ⟨r.val + c.val, hc⟩) / A[r, r:n ⊓ (r + u)].exp.sum := by
    have div_get (M : ℝ ^ (n × u ⊓ n)) (v : Fin n → ℝ) :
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
  rw [← BandPart_0.eq.TriuTril (𝟙[n, n] : ℝ* ^ (n × n))]
  have hX := XEqSoftmaxAdd_Mul_InftyDivBandPartExp (l := 0) (u := u - 1) A i j
  have hbr :
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) =
      ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part 0 (u - 1)) * ∞) := by
    ext i j
    change (A : ℝ* ^ (n × n)) i j + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞ =
      (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part 0 (u - 1)) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  rw [← hbr] at hX
  refine (hX).trans (XEq.of.Eq ?_)
  have hite :
    Div.div (((A.exp.tril (u - 1 : ℕ)).triu) i j)
      (Function.sum (Function.exp (Function.getSliceFin A[i]
        ⟨↑((i : ℕ) - 0), ↑(n ⊓ ((i : ℕ) + (u - 1) + 1)), 1⟩))) =
      if (j : ℤ) ∈ Set.Ioo ((i : ℤ) - ((1 : ℕ) : ℤ)) ((i : ℤ) + (u : ℤ)) then
        A[i][j].exp / A[i, (i + 1 - 1 : ℕ): n ⊓ (i + u)].exp.sum
      else
        0 := by
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
    rw [← BandPart_0.eq.TriuTril A.exp]
    simp only [BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply, Matrix.exp, Exp.exp]
    have hband :
      (-((0 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
        ((1 : ℕ) : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((0 : ℕ) : ℤ)) ↔
        (j : ℤ) ∈ Set.Ioo ((i : ℤ) - ((1 : ℕ) : ℤ)) ((i : ℤ) + (u : ℤ)) := by
      simp only [Set.mem_Ioo]
      constructor <;> intro h <;> omega
    have hstart : (i : ℕ) - 0 = i + 1 - 1 := by omega
    have hstop : n ⊓ ((i : ℕ) + (u - 1) + 1) = n ⊓ ((i : ℕ) + u) := by omega
    have hcast : ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) = (n : ℤ) ⊓ ((i : ℤ) + (u : ℤ)) := by
      rw [Nat.cast_min, Nat.cast_add]
    if hmem :
      -((0 : ℕ) : ℤ) ≤ (j : ℤ) - (i : ℤ) ∧ (j : ℤ) - (i : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
        ((1 : ℕ) : ℤ) ∣ (j : ℤ) - (i : ℤ) + ((0 : ℕ) : ℤ) then
      rw [ite_eq_left hmem, ite_eq_left (hband.mp hmem), hstart, hstop]
      simp only [Function.sum, finsum_eq_sum_of_fintype, Function.exp, Function.getSliceFin,
        Exp.exp, GetElem.getElem]
      rw [hcast]
      rfl
    else
      rw [ite_eq_right hmem, ite_eq_right (mt hband.mpr hmem)]
      exact zero_div _
  simp only [HDiv.hDiv, Matrix.of_apply, Transpose.transpose, Function.transpose]
  rw [BandPart_0.eq.TriuTril A.exp, hite]
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
    finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, Set.mem_Ioo]
  rw [show (i + 1 - 1 : ℕ) = i.val by omega]
  split_ifs <;> try omega
  all_goals
    simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast]; omega)
      [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, GetElem.getElem]
  all_goals
    (try split_ifs) <;> try omega
  all_goals
    try rw [Hyperreal.coe_zero]
  all_goals try rw [Vector.GetCast.eq.Get.of.Eq.fun]
  all_goals try simp only [Fin.cast_mk]
  all_goals try rw [Vector.GetGet_Slice0.eq.Get.fun]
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

/-- Upper-band softmax reassembled from the compact log-domain block.

Each row of `z` is the in-band window of `A`, truncated at the right edge on the last rows and padded with \(-\infty\), minus the log of that window's exp-sum. Unused pads exponentiate to \(0\). The softmax equals that block after `exp`, with zeros outside the band. Width `n ⊓ u` is the Python width `u` when `u ≤ n`. This is the log-domain form of the [exp-domain block](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append). -/

@[path]
private lemma upper_triangle
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ* ^ (n × n ⊓ u) :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (((A : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ*))
      ([i < n ⊓ u] ((((A : ℝ* ^ (n × n))[n - n ⊓ u + i]'(by have := i.isLt; have := inf_le_left (a := n) (b := u); omega))[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (n ⊓ u) → ℝ*)) :
      ℝ* ^ (n × n ⊓ u)) - (([i < n]
        (A[i, i:n ⊓ (i + u)].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((A : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (Matrix.vstack
      ([i < n - n ⊓ u] ((0 : Fin i → ℝ*) ++ ((z[i]'(by omega)).exp : Fin (n ⊓ u) → ℝ*) ++ (0 : Fin (n - i - n ⊓ u) → ℝ*) : Fin n → ℝ*))
      ([i < n ⊓ u] ((0 : Fin (n - n ⊓ u + i) → ℝ*) ++ ((z[n - n ⊓ u + i]'(by omega))[:n ⊓ u - i].exp : Fin (n ⊓ u - i) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro hF1 hF2 hF3 hF4 hF5 hF6 hF7 zS
  have hmin_le_n : n ⊓ u ≤ n := inf_le_left
  let z : ℝ ^ (n × n ⊓ u) :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (A[i, i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ))
      ([i < n ⊓ u] ((A[n - n ⊓ u + i, n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (n ⊓ u) → ℝ)) :
      ℝ ^ (n × n ⊓ u)) - (([i < n]
        (A[i, i:n ⊓ (i + u)].exp.sum.log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  have sub_getS (M : ℝ* ^ (n × n ⊓ u)) (v : Fin n → Fin 1 → ℝ*) (r : Fin n) (c : Fin (n ⊓ u)) :
    (M - v) r c = M r c - v r 0 := rfl
  have htrS (v : Fin n → ℝ*) (r : Fin n) : (((v : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ) r 0 = v r := rfl
  have hzS (r : Fin n) (c : Fin (n ⊓ u)) :
    zS r c =
      (if h : r.val + c.val < n then ((A r ⟨r.val + c.val, h⟩ : ℝ) : ℝ*) else (-∞ : ℝ*)) - (A[r, r: n ⊓ (r + u)].exp.sum.log : ℝ*) := by
    unfold zS
    rw [sub_getS]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hF1.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    rw [htrS]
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
      rw [GetSliceFin hs]
      erw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
      rfl
    else
      rw [dite_eq_right hr]
      have hle : n - n ⊓ u ≤ r.val := Nat.le_of_not_gt hr
      let k : Fin (n ⊓ u) := ⟨r.val - (n - n ⊓ u), by omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hF2 k).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hc : (r : ℕ) + (c : ℕ) < n then
        have hcond : (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hF4 k).out)]
        simp only [Fin.cast]
        have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((r.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((n - n ⊓ u + (r.val - (n - n ⊓ u)) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hmin_le_n]
        rw [GetSliceFin hs]
        erw [Vector.GetGet_Slice.eq.Get_Add.fun]
        simp only [GetElem.getElem]
        have hrow : (⟨n - n ⊓ u + (r.val - (n - n ⊓ u)), by omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          omega
        rw [hrow]
        congr 1
        apply congrArg (fun q => ((A r q : ℝ) : ℝ*))
        apply Fin.ext
        simp
        omega
      else
        have hcond : ¬ (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_right hcond, dite_eq_right hc]
        congr 1
        exact mul_one (-∞ : ℝ*)
  have hvalidS (r : Fin n) (c : Fin (n ⊓ u)) (hc : r.val + c.val < n) :
    (zS r c).exp = ((Real.exp (z r c) : ℝ) : ℝ*) := by
    have hzR (r : Fin n) (c : Fin (n ⊓ u)) :
      z r c =
        (if h : r.val + c.val < n then A r ⟨r.val + c.val, h⟩ else 0) - A[r, r: n ⊓ (r + u)].exp.sum.log := by
      have sub_get (M : ℝ ^ (n × n ⊓ u)) (v : Fin n → Fin 1 → ℝ) :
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
        rw [GetSliceFin hs]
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
        if hc' : (r : ℕ) + (c : ℕ) < n then
          have hcond : (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
          rw [dite_eq_left hcond, dite_eq_left hc']
          rw [GetCast.eq.Get.of.Eq.fun (h := (hF4 k).out)]
          simp only [Fin.cast]
          have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((r.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
              ⟨((n - n ⊓ u + (r.val - (n - n ⊓ u)) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
            congr 1
            rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub hmin_le_n]
          rw [GetSliceFin hs]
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
          rw [dite_eq_right hcond, dite_eq_right hc']
    rw [hzS, hzR, dite_eq_left hc, dite_eq_left hc]
    have hnorm : ((A r ⟨r.val + c.val, hc⟩ : ℝ) : ℝ*) - (A[r, r: n ⊓ (r + u)].exp.sum.log : ℝ*) =
        ((A r ⟨r.val + c.val, hc⟩ - A[r, r: n ⊓ (r + u)].exp.sum.log : ℝ) : ℝ*) :=
      (Hyperreal.coe_sub _ _).symm
    rw [hnorm]
    rfl
  have hscatEq :
    (Matrix.vstack
      ([i < n - n ⊓ u] ((0 : Fin i → ℝ*) ++ ((zS[i]'(by omega)).exp : Fin (n ⊓ u) → ℝ*) ++ (0 : Fin (n - i - n ⊓ u) → ℝ*) : Fin n → ℝ*))
      ([i < n ⊓ u] ((0 : Fin (n - n ⊓ u + i) → ℝ*) ++ ((zS[n - n ⊓ u + i]'(by omega))[:n ⊓ u - i].exp : Fin (n ⊓ u - i) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) =
    (↑(Matrix.vstack
      ([i < n - n ⊓ u] ((0 : Fin i → ℝ) ++ ((z[i]'(by omega)).exp : Fin (n ⊓ u) → ℝ) ++ (0 : Fin (n - i - n ⊓ u) → ℝ) : Fin n → ℝ))
      ([i < n ⊓ u] ((0 : Fin (n - n ⊓ u + i) → ℝ) ++ ((z[n - n ⊓ u + i]'(by omega))[:n ⊓ u - i].exp : Fin (n ⊓ u - i) → ℝ) : Fin n → ℝ)) :
      ℝ ^ (n × n)) : ℝ* ^ (n × n)) := by
    have hscatS (p q : Fin n) :
      (Matrix.vstack
        ([t < n - n ⊓ u] ((0 : Fin t → ℝ*) ++ ((zS[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (n ⊓ u) → ℝ*) ++ (0 : Fin (n - t - n ⊓ u) → ℝ*) : Fin n → ℝ*))
        ([t < n ⊓ u] ((0 : Fin (n - n ⊓ u + t) → ℝ*) ++ ((zS[n - n ⊓ u + t]'(by have := t.isLt; omega))[:n ⊓ u - t].exp : Fin (n ⊓ u - t) → ℝ*) : Fin n → ℝ*)) :
        ℝ* ^ (n × n)) p q =
        if hpq : (p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u then
          (zS p ⟨(q : ℕ) - p, by have := p.isLt; have := q.isLt; omega⟩).exp
        else
          0 := by
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hF1.out]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hp : (p : ℕ) < n - n ⊓ u then
        have : Fact ((p : ℕ) + n ⊓ u + (n - p - n ⊓ u) = n) := hF6 ⟨p, hp⟩
        rw [dite_eq_left hp]
        rw [GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        if hqL : (q : ℕ) < p + n ⊓ u then
          rw [dite_eq_left (by omega)]
          rw [GetAppend.eq.Ite_Get.fun]
          simp only [Fin.val_cast, Pi.zero_apply]
          if hq0 : (q : ℕ) < p then
            rw [dite_eq_left hq0]
            have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u) := by omega
            rw [dite_eq_right this]
          else
            rw [dite_eq_right hq0]
            have hband : (p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u := ⟨Nat.le_of_not_gt hq0, hqL⟩
            rw [dite_eq_left hband]
            apply congrArg Hyperreal.exp
            apply congrArg (zS p)
            apply Fin.ext
            simp
            omega
        else
          rw [dite_eq_right (by omega)]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u) := by omega
          rw [dite_eq_right this]
          simp
      else
        have hle : n - n ⊓ u ≤ (p : ℕ) := Nat.le_of_not_gt hp
        let k : Fin (n ⊓ u) := ⟨(p : ℕ) - (n - n ⊓ u), by have := p.isLt; omega⟩
        have hrow : n - n ⊓ u + ((p : ℕ) - (n - n ⊓ u)) + (n ⊓ u - ((p : ℕ) - (n - n ⊓ u))) = n := by
          have := (hF7 k).out
          simp [k] at this
          exact this
        have : Fact (n - n ⊓ u + ((p : ℕ) - (n - n ⊓ u)) + (n ⊓ u - ((p : ℕ) - (n - n ⊓ u))) = n) := ⟨hrow⟩
        rw [dite_eq_right hp]
        rw [GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        simp only [Pi.zero_apply, Fin.val_cast]
        if hq0 : (q : ℕ) < p then
          have : (q : ℕ) < n - n ⊓ u + k := by simp [k]; omega
          rw [dite_eq_left this]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u) := by omega
          rw [dite_eq_right this]
        else
          have hqge : (p : ℕ) ≤ q := Nat.le_of_not_gt hq0
          if hband : (q : ℕ) < p + n ⊓ u then
            rw [dite_eq_right (by simp [k]; omega)]
            erw [GetCast.eq.Get.of.Eq.fun (h := (hF5 k).out)]
            simp only [Fin.cast]
            have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - (k.val : ℤ), 1⟩ : Slice) =
                ⟨((0 : ℕ) : ℤ), ((n ⊓ u - k.val : ℕ) : ℤ), 1⟩ := by
              congr 1
              exact (Int.natCast_sub (le_of_lt k.isLt)).symm
            simp only [Function.exp, Exp.exp]
            rw [GetSliceFin hs]
            rw [GetGet_Slice.eq.Get_Add.fun]
            have hband' : (p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u := ⟨hqge, hband⟩
            rw [dite_eq_left hband']
            have hrow : (⟨n - n ⊓ u + (k : ℕ), by have := k.isLt; omega⟩ : Fin n) = p := by
              apply Fin.ext
              simp [k]
              omega
            simp only [GetElem.getElem]
            rw [hrow]
            apply congrArg Hyperreal.exp
            apply congrArg (zS p)
            apply Fin.ext
            simp
            omega
            all_goals try exact Fact.out
            all_goals try assumption
          else
            exact (hband (by have := q.isLt; have := p.isLt; omega)).elim
        all_goals try assumption
        all_goals try exact Fact.out
      all_goals try exact (hF7 k).out
      all_goals try assumption
      all_goals try exact Fact.out
    have hscatR0 (p q : Fin n) :
      (Matrix.vstack
        ([t < n - n ⊓ u] ((0 : Fin t → ℝ) ++ ((z[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (n ⊓ u) → ℝ) ++ (0 : Fin (n - t - n ⊓ u) → ℝ) : Fin n → ℝ))
        ([t < n ⊓ u] ((0 : Fin (n - n ⊓ u + t) → ℝ) ++ ((z[n - n ⊓ u + t]'(by have := t.isLt; omega))[:n ⊓ u - t].exp : Fin (n ⊓ u - t) → ℝ) : Fin n → ℝ)) :
        ℝ ^ (n × n)) p q =
        if hpq : (p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u then
          (z p ⟨(q : ℕ) - p, by have := p.isLt; have := q.isLt; omega⟩).exp
        else
          0 := by
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hF1.out]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hp : (p : ℕ) < n - n ⊓ u then
        have : Fact ((p : ℕ) + n ⊓ u + (n - p - n ⊓ u) = n) := hF6 ⟨p, hp⟩
        rw [dite_eq_left hp]
        rw [GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        if hqL : (q : ℕ) < p + n ⊓ u then
          rw [dite_eq_left (by omega)]
          rw [GetAppend.eq.Ite_Get.fun]
          simp only [Fin.val_cast, Pi.zero_apply]
          if hq0 : (q : ℕ) < p then
            rw [dite_eq_left hq0]
            have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u) := by omega
            rw [dite_eq_right this]
          else
            rw [dite_eq_right hq0]
            have hband : (p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u := ⟨Nat.le_of_not_gt hq0, hqL⟩
            rw [dite_eq_left hband]
            simp only [Function.exp, Exp.exp]
            apply congrArg Real.exp
            apply congrArg (z p)
            apply Fin.ext
            simp
            omega
        else
          rw [dite_eq_right (by omega)]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u) := by omega
          rw [dite_eq_right this]
          simp
      else
        have hle : n - n ⊓ u ≤ (p : ℕ) := Nat.le_of_not_gt hp
        let k : Fin (n ⊓ u) := ⟨(p : ℕ) - (n - n ⊓ u), by have := p.isLt; omega⟩
        have hrow : n - n ⊓ u + ((p : ℕ) - (n - n ⊓ u)) + (n ⊓ u - ((p : ℕ) - (n - n ⊓ u))) = n := by
          have := (hF7 k).out
          simp [k] at this
          exact this
        have : Fact (n - n ⊓ u + ((p : ℕ) - (n - n ⊓ u)) + (n ⊓ u - ((p : ℕ) - (n - n ⊓ u))) = n) := ⟨hrow⟩
        rw [dite_eq_right hp]
        rw [GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        simp only [Pi.zero_apply, Fin.val_cast]
        if hq0 : (q : ℕ) < p then
          have : (q : ℕ) < n - n ⊓ u + k := by simp [k]; omega
          rw [dite_eq_left this]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u) := by omega
          rw [dite_eq_right this]
        else
          have hqge : (p : ℕ) ≤ q := Nat.le_of_not_gt hq0
          if hband : (q : ℕ) < p + n ⊓ u then
            rw [dite_eq_right (by simp [k]; omega)]
            erw [GetCast.eq.Get.of.Eq.fun (h := (hF5 k).out)]
            simp only [Fin.cast]
            have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - (k.val : ℤ), 1⟩ : Slice) =
                ⟨((0 : ℕ) : ℤ), ((n ⊓ u - k.val : ℕ) : ℤ), 1⟩ := by
              congr 1
              exact (Int.natCast_sub (le_of_lt k.isLt)).symm
            simp only [Function.exp, Exp.exp]
            rw [GetSliceFin hs]
            rw [GetGet_Slice.eq.Get_Add.fun]
            have hband' : (p : ℕ) ≤ q ∧ (q : ℕ) < p + n ⊓ u := ⟨hqge, hband⟩
            rw [dite_eq_left hband']
            have hrow : (⟨n - n ⊓ u + (k : ℕ), by have := k.isLt; omega⟩ : Fin n) = p := by
              apply Fin.ext
              simp [k]
              omega
            simp only [GetElem.getElem]
            rw [hrow]
            apply congrArg Real.exp
            apply congrArg (z p)
            apply Fin.ext
            simp
            omega
            all_goals try exact Fact.out
            all_goals try assumption
          else
            exact (hband (by have := q.isLt; have := p.isLt; omega)).elim
        all_goals try assumption
        all_goals try exact Fact.out
      all_goals try exact (hF7 k).out
      all_goals try assumption
      all_goals try exact Fact.out
    ext p q
    refine (hscatS p q).trans ?_
    change _ = (((Matrix.vstack
          ([t < n - n ⊓ u] ((0 : Fin t → ℝ) ++ ((z[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (n ⊓ u) → ℝ) ++ (0 : Fin (n - t - n ⊓ u) → ℝ) : Fin n → ℝ))
          ([t < n ⊓ u] ((0 : Fin (n - n ⊓ u + t) → ℝ) ++ ((z[n - n ⊓ u + t]'(by have := t.isLt; omega))[:n ⊓ u - t].exp : Fin (n ⊓ u - t) → ℝ) : Fin n → ℝ)) :
          ℝ ^ (n × n)) p q : ℝ) : ℝ*)
    rw [hscatR0]
    split_ifs with hpq
    ·
      have hcol : (q : ℕ) - (p : ℕ) < n ⊓ u :=
        Nat.sub_lt_left_of_lt_add hpq.1 (by simpa [Nat.add_comm] using hpq.2)
      let c : Fin (n ⊓ u) := ⟨(q : ℕ) - p, hcol⟩
      refine hvalidS p c ?_
      change (p : ℕ) + ((q : ℕ) - p) < n
      have := q.isLt
      have := hpq.1
      omega
    · rfl
  rw [hscatEq]
  let zD : ℝ ^ (n × n ⊓ u) :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (A[i, i:i + n ⊓ u].exp : Fin (n ⊓ u) → ℝ))
      ([i < n ⊓ u] ((A[n - n ⊓ u + i, n - n ⊓ u + i:n].exp : Fin (n ⊓ u - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (n ⊓ u) → ℝ)) :
      ℝ ^ (n × n ⊓ u)) / (([i < n] A[i, i: n ⊓ (i + u)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  have hz (r : Fin n) (c : Fin (n ⊓ u)) :
    z r c =
      (if h : r.val + c.val < n then A r ⟨r.val + c.val, h⟩ else 0) - A[r, r: n ⊓ (r + u)].exp.sum.log := by
    have sub_get (M : ℝ ^ (n × n ⊓ u)) (v : Fin n → Fin 1 → ℝ) :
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
      rw [GetSliceFin hs]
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
        rw [GetSliceFin hs]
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
    have div_get (M : ℝ ^ (n × n ⊓ u)) (v : Fin n → Fin 1 → ℝ) :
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
      rw [GetSliceFin hs]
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
        rw [GetSliceFin hs]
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
    have hpos := A.Lt0SumExpGet (l := 1) (u := u) r
    rw [show (r + 1 - 1 : ℕ) = r.val by omega] at hpos
    rw [Real.exp_sub, Real.exp_log hpos]
  convert main (u := u) (n := n) A
  dsimp only
  congr!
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
      rw [GetSliceFin hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
      congr 1
      exact Fin.ext (by simp [col])
    have hsliceD : zD[n - n ⊓ u + x].getSliceFin ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - (x.val : ℤ), 1⟩ c = zD r col := by
      rw [GetSliceFin hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
      congr 1
      exact Fin.ext (by simp [col])
    simp only [Function.exp, Exp.exp]
    rw [hslice, hrow r col hc, ← hsliceD]

/-- The upper triangular log block pads the unused tail of each truncated
window with \(-\infty\). Only the valid prefix is exponentiated. -/
@[path]
private lemma upper_triangle_tf
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ* ^ (n × u ⊓ n) :=
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] (((A : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
      ([i < u ⊓ n - 1] ((((A : ℝ* ^ (n × n))[n - (u ⊓ n - 1) + i]'(by have := i.isLt; omega))[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*)) : ℝ* ^ (n × u ⊓ n)) - (([i < n] (Real.log A[i, i:n ⊓ (i + u)].exp.sum : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((A : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] ((0 : Fin i → ℝ*) ++ ((z[i]'(by omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - i - u ⊓ n) → ℝ*) : Fin n → ℝ*))
      ([i < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ*) ++ ((z[n - (u ⊓ n - 1) + i]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - i : ℕ)].exp : Fin (u ⊓ n - 1 - i) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro hFrows hFslice hFtrunc hFpad hFleft hFright hFpref zS i j
  let z : ℝ ^ (n × u ⊓ n) :=
    (Matrix.vstack
      ([t < n - (u ⊓ n - 1)] (A[t, t:(t + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ))
      ([t < u ⊓ n - 1] ((A[n - (u ⊓ n - 1) + t, (n - (u ⊓ n - 1) + t : ℕ):n] : Fin (u ⊓ n - 1 - t) → ℝ) ++ (0 : Fin (t + 1) → ℝ) : Fin (u ⊓ n) → ℝ)) : ℝ ^ (n × u ⊓ n)) - (([t < n] (Real.log A[t, t:n ⊓ (t + u)].exp.sum : ℝ) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  let D : ℝ ^ (n × u ⊓ n) :=
    (Matrix.vstack
      ([t < n - (u ⊓ n - 1)] (A[t, t:(t + u ⊓ n : ℕ)].exp : Fin (u ⊓ n) → ℝ))
      ([t < u ⊓ n - 1] ((A[n - (u ⊓ n - 1) + t, (n - (u ⊓ n - 1) + t : ℕ):n].exp : Fin (u ⊓ n - 1 - t) → ℝ) ++ (0 : Fin (t + 1) → ℝ) : Fin (u ⊓ n) → ℝ)) : ℝ ^ (n × u ⊓ n)) / (([t < n] A[t, t:n ⊓ (t + u)].exp.sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  have hd :
    ((A : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
      ↑(Matrix.vstack
        ([t < n - (u ⊓ n - 1)] ((0 : Fin t → ℝ) ++ (D[t]'(by omega) : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - t - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([t < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + t) → ℝ) ++ ((D[n - (u ⊓ n - 1) + t]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - t : ℕ)] : Fin (u ⊓ n - 1 - t) → ℝ) : Fin n → ℝ)) :
        ℝ ^ (n × n)) :=
    tf (u := u) A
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
    have div_get (M : ℝ ^ (n × u ⊓ n)) (v : Fin n → ℝ) :
      (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
    have he (x : ℝ) : Real.exp x / A[r, r:n ⊓ (r + u)].exp.sum =
        Real.exp (x - Real.log A[r, r:n ⊓ (r + u)].exp.sum) := by
      rw [Real.exp_sub, Real.exp_log hp]
    have sub_get (M : ℝ ^ (n × u ⊓ n)) (v : Fin n → Fin 1 → ℝ) :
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
  have hstackS (r : Fin n) (c : Fin (u ⊓ n)) :
    (Matrix.vstack
      ([t < n - (u ⊓ n - 1)] (((A : ℝ* ^ (n × n))[t]'(by have := t.isLt; omega))[t:(t + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
      ([t < u ⊓ n - 1] ((((A : ℝ* ^ (n × n))[n - (u ⊓ n - 1) + t]'(by have := t.isLt; omega))[(n - (u ⊓ n - 1) + t : ℕ):n] : Fin (u ⊓ n - 1 - t) → ℝ*) ++ -∞ * (1 : Fin (t + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
      ℝ* ^ (n × u ⊓ n)) r c =
      if h : (r : ℕ) + c < n then ((A r ⟨(r : ℕ) + c, h⟩ : ℝ) : ℝ*) else (-∞ : ℝ*) := by
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : (r : ℕ) < n - (u ⊓ n - 1) then
      rw [dite_eq_left hr]
      have hlt : (r : ℕ) + c < n := by
        have := c.isLt
        have := (hFslice ⟨r, hr⟩).out
        omega
      rw [dite_eq_left hlt]
      rw [GetCast.eq.Get.of.Eq.fun (h := (hFslice ⟨r, hr⟩).out)]
      simp only [Fin.cast]
      rw [GetGet_Slice.eq.Get_Add.fun]
      rfl
    else
      rw [dite_eq_right hr]
      have hle : n - (u ⊓ n - 1) ≤ (r : ℕ) := Nat.le_of_not_gt hr
      let k : Fin (u ⊓ n - 1) := ⟨(r : ℕ) - (n - (u ⊓ n - 1)), by have := r.isLt; omega⟩
      have hk : k.val = (r : ℕ) - (n - (u ⊓ n - 1)) := rfl
      have hnk : n - (r : ℕ) = u ⊓ n - 1 - k.val := by
        have := r.isLt
        simp [hk]
        omega
      rw [GetCast.eq.Get.of.Eq.fun (h := (hFpad k).out)]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      if hc : (r : ℕ) + c < n then
        have hcond : (c : ℕ) < u ⊓ n - 1 - k.val := by
          have := c.isLt
          omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hFtrunc k).out)]
        simp only [Fin.cast]
        rw [GetGet_Slice.eq.Get_Add.fun]
        have hrowNat : n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))) = (r : ℕ) := by omega
        have hfin : (⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))), by have := r.isLt; omega⟩ : Fin n) = r := Fin.ext hrowNat
        change ((A : ℝ* ^ (n × n)) (⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))), by have := r.isLt; omega⟩ : Fin n) ⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))) + (c : ℕ), by omega⟩) = ((A r ⟨(r : ℕ) + c, hc⟩ : ℝ) : ℝ*)
        rw [hfin]
        apply congrArg (fun q => ((A r q : ℝ) : ℝ*))
        apply Fin.ext
        simp [hrowNat]
      else
        have hcond : ¬ (c : ℕ) < u ⊓ n - 1 - k.val := by
          intro hlt
          exact hc (by omega)
        rw [dite_eq_right hcond, dite_eq_right hc]
        exact mul_one (-∞ : ℝ*)
  have hzS (r : Fin n) (c : Fin (u ⊓ n)) :
    zS r c =
      (if h : r.val + c.val < n then ((A r ⟨r.val + c.val, h⟩ : ℝ) : ℝ*) else (-∞ : ℝ*)) - (Real.log A[r, r:n ⊓ (r + u)].exp.sum : ℝ*) := by
    have sub_getS (M : ℝ* ^ (n × u ⊓ n)) (v : Fin n → Fin 1 → ℝ*) :
      (M - v) r c = M r c - v r 0 := rfl
    have htrS (v : Fin n → ℝ*) : (((v : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ) r 0 = v r := rfl
    unfold zS
    dsimp only at hstackS
    rw [sub_getS, htrS, hstackS]
  have hzR (r : Fin n) (c : Fin (u ⊓ n)) :
    z r c =
      (if h : r.val + c.val < n then A r ⟨r.val + c.val, h⟩ else 0) - Real.log A[r, r:n ⊓ (r + u)].exp.sum := by
    have sub_get (M : ℝ ^ (n × u ⊓ n)) (v : Fin n → Fin 1 → ℝ) :
      (M - v) r c = M r c - v r 0 := rfl
    have htr (v : Fin n → ℝ) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
    have hstack (r : Fin n) (c : Fin (u ⊓ n)) :
      (Matrix.vstack
        ([t < n - (u ⊓ n - 1)] (A[t, t:(t + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ))
        ([t < u ⊓ n - 1] ((A[n - (u ⊓ n - 1) + t, (n - (u ⊓ n - 1) + t : ℕ):n] : Fin (u ⊓ n - 1 - t) → ℝ) ++ (0 : Fin (t + 1) → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ (n × u ⊓ n)) r c =
        if h : (r : ℕ) + c < n then A r ⟨(r : ℕ) + c, h⟩ else 0 := by
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hr : (r : ℕ) < n - (u ⊓ n - 1) then
        rw [dite_eq_left hr]
        have hlt : (r : ℕ) + c < n := by
          have := c.isLt
          have := (hFslice ⟨r, hr⟩).out
          omega
        rw [dite_eq_left hlt]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hFslice ⟨r, hr⟩).out)]
        simp only [Fin.cast]
        rw [GetGet_Slice.eq.Get_Add.fun]
        rfl
      else
        rw [dite_eq_right hr]
        have hle : n - (u ⊓ n - 1) ≤ (r : ℕ) := Nat.le_of_not_gt hr
        let k : Fin (u ⊓ n - 1) := ⟨(r : ℕ) - (n - (u ⊓ n - 1)), by have := r.isLt; omega⟩
        have hk : k.val = (r : ℕ) - (n - (u ⊓ n - 1)) := rfl
        have hnk : n - (r : ℕ) = u ⊓ n - 1 - k.val := by
          have := r.isLt
          simp [hk]
          omega
        rw [GetCast.eq.Get.of.Eq.fun (h := (hFpad k).out)]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        if hc : (r : ℕ) + c < n then
          have hcond : (c : ℕ) < u ⊓ n - 1 - k.val := by
            have := c.isLt
            omega
          rw [dite_eq_left hcond, dite_eq_left hc]
          rw [GetCast.eq.Get.of.Eq.fun (h := (hFtrunc k).out)]
          simp only [Fin.cast]
          rw [GetGet_Slice.eq.Get_Add.fun]
          have hrowNat : n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))) = (r : ℕ) := by omega
          have hfin : (⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))), by have := r.isLt; omega⟩ : Fin n) = r := Fin.ext hrowNat
          change A (⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))), by have := r.isLt; omega⟩ : Fin n) ⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))) + (c : ℕ), by omega⟩ = A r ⟨(r : ℕ) + c, hc⟩
          rw [hfin]
          congr 1
          apply Fin.ext
          simp [hrowNat]
        else
          have hcond : ¬ (c : ℕ) < u ⊓ n - 1 - k.val := by
            intro hlt
            exact hc (by omega)
          rw [dite_eq_right hcond, dite_eq_right hc]
          simp
    unfold z
    dsimp only at hstack
    rw [sub_get, htr, hstack]
  have hvalidS (r : Fin n) (c : Fin (u ⊓ n)) (hc : r.val + c.val < n) :
    (zS r c).exp = ((Real.exp (z r c) : ℝ) : ℝ*) := by
    rw [hzS, hzR, dite_eq_left hc, dite_eq_left hc]
    have hnorm : ((A r ⟨r.val + c.val, hc⟩ : ℝ) : ℝ*) - (Real.log A[r, r:n ⊓ (r + u)].exp.sum : ℝ*) =
        ((A r ⟨r.val + c.val, hc⟩ - Real.log A[r, r:n ⊓ (r + u)].exp.sum : ℝ) : ℝ*) :=
      (Hyperreal.coe_sub _ _).symm
    rw [hnorm]
    rfl
  have hscatEq :
    (Matrix.vstack
      ([t < n - (u ⊓ n - 1)] ((0 : Fin t → ℝ*) ++ ((zS[t]'(by omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - t - u ⊓ n) → ℝ*) : Fin n → ℝ*))
      ([t < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + t) → ℝ*) ++ ((zS[n - (u ⊓ n - 1) + t]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - t : ℕ)].exp : Fin (u ⊓ n - 1 - t) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) =
    (↑(Matrix.vstack
      ([t < n - (u ⊓ n - 1)] ((0 : Fin t → ℝ) ++ ((z[t]'(by omega)).exp : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - t - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([t < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + t) → ℝ) ++ ((z[n - (u ⊓ n - 1) + t]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - t : ℕ)].exp : Fin (u ⊓ n - 1 - t) → ℝ) : Fin n → ℝ)) :
      ℝ ^ (n × n)) : ℝ* ^ (n × n)) := by
    have hscatS (p q : Fin n) :
      (Matrix.vstack
        ([t < n - (u ⊓ n - 1)] ((0 : Fin t → ℝ*) ++ ((zS[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - t - u ⊓ n) → ℝ*) : Fin n → ℝ*))
        ([t < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + t) → ℝ*) ++ ((zS[n - (u ⊓ n - 1) + t]'(by have := t.isLt; omega))[(0 : ℕ):(u ⊓ n - 1 - t : ℕ)].exp : Fin (u ⊓ n - 1 - t) → ℝ*) : Fin n → ℝ*)) :
        ℝ* ^ (n × n)) p q =
        if hpq : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n then
          (zS p ⟨(q : ℕ) - p, by have := p.isLt; have := q.isLt; omega⟩).exp
        else
          0 := by
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hp : (p : ℕ) < n - (u ⊓ n - 1) then
        have : Fact ((p : ℕ) + u ⊓ n + (n - p - u ⊓ n) = n) := hFleft ⟨p, hp⟩
        rw [dite_eq_left hp]
        rw [GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        if hqL : (q : ℕ) < p + u ⊓ n then
          rw [dite_eq_left (by omega)]
          rw [GetAppend.eq.Ite_Get.fun]
          simp only [Fin.val_cast, Pi.zero_apply]
          if hq0 : (q : ℕ) < p then
            rw [dite_eq_left hq0]
            have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n) := by omega
            rw [dite_eq_right this]
          else
            rw [dite_eq_right hq0]
            have hband : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n := ⟨Nat.le_of_not_gt hq0, hqL⟩
            rw [dite_eq_left hband]
            apply congrArg Hyperreal.exp
            apply congrArg (zS p)
            apply Fin.ext
            simp
            omega
        else
          rw [dite_eq_right (by omega)]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n) := by omega
          rw [dite_eq_right this]
          simp
      else
        have hle : n - (u ⊓ n - 1) ≤ (p : ℕ) := Nat.le_of_not_gt hp
        let k : Fin (u ⊓ n - 1) := ⟨(p : ℕ) - (n - (u ⊓ n - 1)), by have := p.isLt; omega⟩
        have hrow : n - (u ⊓ n - 1) + ((p : ℕ) - (n - (u ⊓ n - 1))) + (u ⊓ n - 1 - ((p : ℕ) - (n - (u ⊓ n - 1)))) = n := by
          have := (hFright k).out
          simpa [k] using this
        have : Fact (n - (u ⊓ n - 1) + ((p : ℕ) - (n - (u ⊓ n - 1))) + (u ⊓ n - 1 - ((p : ℕ) - (n - (u ⊓ n - 1)))) = n) := ⟨hrow⟩
        rw [dite_eq_right hp]
        rw [GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        simp only [Pi.zero_apply, Fin.val_cast]
        if hq0 : (q : ℕ) < p then
          have : (q : ℕ) < n - (u ⊓ n - 1) + k := by simp [k]; omega
          rw [dite_eq_left this]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n) := by omega
          rw [dite_eq_right this]
        else
          have hqge : (p : ℕ) ≤ q := Nat.le_of_not_gt hq0
          if hband : (q : ℕ) < p + u ⊓ n then
            rw [dite_eq_right (by simp [k]; omega)]
            erw [GetCast.eq.Get.of.Eq.fun (h := (hFpref k).out)]
            simp only [Fin.cast]
            have hs : (⟨(0 : ℕ), ↑(u ⊓ n - 1 - ((p : ℕ) - (n - (u ⊓ n - 1)))), 1⟩ : Slice) =
                ⟨((0 : ℕ) : ℤ), ((u ⊓ n - 1 - ((p : ℕ) - (n - (u ⊓ n - 1))) : ℕ) : ℤ), 1⟩ := by
              congr 1
            simp only [Function.exp, Exp.exp]
            rw [GetSliceFin hs]
            rw [GetGet_Slice.eq.Get_Add.fun]
            have hband' : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n := ⟨hqge, hband⟩
            rw [dite_eq_left hband']
            have hrow : (⟨n - (u ⊓ n - 1) + (k : ℕ), by have := k.isLt; omega⟩ : Fin n) = p := by
              apply Fin.ext
              simp [k]
              omega
            simp only [GetElem.getElem]
            rw [hrow]
            apply congrArg Hyperreal.exp
            apply congrArg (zS p)
            apply Fin.ext
            simp
            omega
            all_goals try exact Fact.out
            all_goals try assumption
          else
            exact (hband (by have := q.isLt; have := p.isLt; omega)).elim
        all_goals try assumption
        all_goals try exact Fact.out
      all_goals try exact (hFright k).out
      all_goals try assumption
      all_goals try exact Fact.out
    have hscatR0 (p q : Fin n) :
      (Matrix.vstack
        ([t < n - (u ⊓ n - 1)] ((0 : Fin t → ℝ) ++ ((z[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - t - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([t < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + t) → ℝ) ++ ((z[n - (u ⊓ n - 1) + t]'(by have := t.isLt; omega))[(0 : ℕ):(u ⊓ n - 1 - t : ℕ)].exp : Fin (u ⊓ n - 1 - t) → ℝ) : Fin n → ℝ)) :
        ℝ ^ (n × n)) p q =
        if hpq : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n then
          (z p ⟨(q : ℕ) - p, by have := p.isLt; have := q.isLt; omega⟩).exp
        else
          0 := by
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hp : (p : ℕ) < n - (u ⊓ n - 1) then
        have : Fact ((p : ℕ) + u ⊓ n + (n - p - u ⊓ n) = n) := hFleft ⟨p, hp⟩
        rw [dite_eq_left hp]
        rw [GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        if hqL : (q : ℕ) < p + u ⊓ n then
          rw [dite_eq_left (by omega)]
          rw [GetAppend.eq.Ite_Get.fun]
          simp only [Fin.val_cast, Pi.zero_apply]
          if hq0 : (q : ℕ) < p then
            rw [dite_eq_left hq0]
            have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n) := by omega
            rw [dite_eq_right this]
          else
            rw [dite_eq_right hq0]
            have hband : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n := ⟨Nat.le_of_not_gt hq0, hqL⟩
            rw [dite_eq_left hband]
            simp only [Function.exp, Exp.exp]
            apply congrArg Real.exp
            apply congrArg (z p)
            apply Fin.ext
            simp
            omega
        else
          rw [dite_eq_right (by omega)]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n) := by omega
          rw [dite_eq_right this]
          simp
      else
        have hle : n - (u ⊓ n - 1) ≤ (p : ℕ) := Nat.le_of_not_gt hp
        let k : Fin (u ⊓ n - 1) := ⟨(p : ℕ) - (n - (u ⊓ n - 1)), by have := p.isLt; omega⟩
        have hrow : n - (u ⊓ n - 1) + ((p : ℕ) - (n - (u ⊓ n - 1))) + (u ⊓ n - 1 - ((p : ℕ) - (n - (u ⊓ n - 1)))) = n := by
          have := (hFright k).out
          simpa [k] using this
        have : Fact (n - (u ⊓ n - 1) + ((p : ℕ) - (n - (u ⊓ n - 1))) + (u ⊓ n - 1 - ((p : ℕ) - (n - (u ⊓ n - 1)))) = n) := ⟨hrow⟩
        rw [dite_eq_right hp]
        rw [GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [GetAppend.eq.Ite_Get.fun]
        simp only [Pi.zero_apply, Fin.val_cast]
        if hq0 : (q : ℕ) < p then
          have : (q : ℕ) < n - (u ⊓ n - 1) + k := by simp [k]; omega
          rw [dite_eq_left this]
          have : ¬ ((p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n) := by omega
          rw [dite_eq_right this]
        else
          have hqge : (p : ℕ) ≤ q := Nat.le_of_not_gt hq0
          if hband : (q : ℕ) < p + u ⊓ n then
            rw [dite_eq_right (by simp [k]; omega)]
            erw [GetCast.eq.Get.of.Eq.fun (h := (hFpref k).out)]
            simp only [Fin.cast]
            have hs : (⟨(0 : ℕ), ↑(u ⊓ n - 1 - ((p : ℕ) - (n - (u ⊓ n - 1)))), 1⟩ : Slice) =
                ⟨((0 : ℕ) : ℤ), ((u ⊓ n - 1 - ((p : ℕ) - (n - (u ⊓ n - 1))) : ℕ) : ℤ), 1⟩ := by
              congr 1
            simp only [Function.exp, Exp.exp]
            rw [GetSliceFin hs]
            rw [GetGet_Slice.eq.Get_Add.fun]
            have hband' : (p : ℕ) ≤ q ∧ (q : ℕ) < p + u ⊓ n := ⟨hqge, hband⟩
            rw [dite_eq_left hband']
            have hrow : (⟨n - (u ⊓ n - 1) + (k : ℕ), by have := k.isLt; omega⟩ : Fin n) = p := by
              apply Fin.ext
              simp [k]
              omega
            simp only [GetElem.getElem]
            rw [hrow]
            apply congrArg Real.exp
            apply congrArg (z p)
            apply Fin.ext
            simp
            omega
            all_goals try exact Fact.out
            all_goals try assumption
          else
            exact (hband (by have := q.isLt; have := p.isLt; omega)).elim
        all_goals try assumption
        all_goals try exact Fact.out
      all_goals try exact (hFright k).out
      all_goals try assumption
      all_goals try exact Fact.out
    ext p q
    refine (hscatS p q).trans ?_
    change _ = (((Matrix.vstack
          ([t < n - (u ⊓ n - 1)] ((0 : Fin t → ℝ) ++ ((z[(t : ℕ)]'(by have := t.isLt; omega)).exp : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - t - u ⊓ n) → ℝ) : Fin n → ℝ))
          ([t < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + t) → ℝ) ++ ((z[n - (u ⊓ n - 1) + t]'(by have := t.isLt; omega))[(0 : ℕ):(u ⊓ n - 1 - t : ℕ)].exp : Fin (u ⊓ n - 1 - t) → ℝ) : Fin n → ℝ)) :
          ℝ ^ (n × n)) p q : ℝ) : ℝ*)
    rw [hscatR0]
    split_ifs with hpq
    ·
      have hcol : (q : ℕ) - (p : ℕ) < u ⊓ n :=
        Nat.sub_lt_left_of_lt_add hpq.1 (by simpa [_root_.add_comm] using hpq.2)
      let c : Fin (u ⊓ n) := ⟨(q : ℕ) - p, hcol⟩
      refine hvalidS p c ?_
      change (p : ℕ) + ((q : ℕ) - p) < n
      have := q.isLt
      have := hpq.1
      omega
    · rfl
  rw [hscatEq]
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
  all_goals try simp only [Vector.GetGet_Slice0.eq.Get.fun]
  all_goals try (erw [LengthSlice.eq.SubMin]; simp only [Nat.sub_zero]; omega)
  all_goals try simp only [Function.exp, Vector.GetGet_Slice0.eq.Get.fun]
  all_goals
    exact hz _ _ (by simp; omega)

/-- The first column of the compact upper triangle carries the diagonal bias.
The final stack includes the last full window. Only valid prefixes are read. -/
@[path]
private lemma biased_upper_triangle
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
-- given
  (A : ℝ ^ (n × n))
  (H : Fin n → ℝ) :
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
  have : Fact (1 + (n ⊓ u - 1) = n ⊓ u) := ⟨by have := NeZero.pos n; have := NeZero.pos u; omega⟩
  have : ∀ i : Fin n,
      Fact (1 + ((n - i) ⊓ u - 1) =
        Slice.length ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have hu := NeZero.pos u
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstop, LengthSlice.eq.SubMin]
    omega
  let z : ℝ* ^ (n × n ⊓ u) :=
    (Matrix.hstack ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ* ^ (n × 1)) (0 : ℝ* ^ (n × n ⊓ u - 1)) : ℝ* ^ (n × n ⊓ u)) + (Matrix.vstack
      ([i < n - n ⊓ u] (((A : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ*))
      ([i < n ⊓ u] ((((A : ℝ* ^ (n × n))[n - n ⊓ u + i]'(by have := i.isLt; have := inf_le_left (a := n) (b := u); omega))[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (n ⊓ u) → ℝ*)) :
      ℝ* ^ (n × n ⊓ u)) - (([i < n]
        ((A[i, i:n ⊓ (i + u)] + (H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  (((A + H • 1 : ℝ ^ (n × n)) : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (Matrix.vstack
      ([i < n - n ⊓ u] ((0 : Fin i → ℝ*) ++ ((z[i]'(by omega)).exp : Fin (n ⊓ u) → ℝ*) ++ (0 : Fin (n - i - n ⊓ u) → ℝ*) : Fin n → ℝ*))
      ([i < n ⊓ u] ((0 : Fin (n - n ⊓ u + i) → ℝ*) ++ ((z[n - n ⊓ u + i]'(by omega))[:n ⊓ u - i].exp : Fin (n ⊓ u - i) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro hrows hpad hfull htail _ _ _ hwidth hwin
  have hu := NeZero.pos u
  let B (A : ℝ ^ (n × n)) : ℝ* ^ (n × n ⊓ u) :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (((A : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ*))
      ([i < n ⊓ u] ((((A : ℝ* ^ (n × n))[n - n ⊓ u + i]'(by have := i.isLt; have := inf_le_left (a := n) (b := u); omega))[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (n ⊓ u) → ℝ*)) :
      ℝ* ^ (n × n ⊓ u))
  have hnorm (i : Fin n) :
    A[i, i:n ⊓ (i + u)] + (H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ) =
      (A + H • 1)[i, i:n ⊓ (i + u)] := by
    funext j
    rw [Pi.add_apply, GetCast.eq.Get.of.Eq.fun (hwin i).out, GetAppend.eq.Ite_Get.fun]
    simp only [GetElem.getElem, Fin.val_cast]
    rw [GetSliceFin.eq.Add_GetSliceFinGet.Ge_0.Eq_Val _ _ _ rfl (by omega), _root_.add_comm]
    simp only [GetElem.getElem]
    split_ifs <;> first | omega | simp
  have hH (r : Fin n) (c : Fin (n ⊓ u)) :
    (Matrix.hstack ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ* ^ (n × 1)) (0 : ℝ* ^ (n × n ⊓ u - 1)) : ℝ* ^ (n × n ⊓ u)) r c =
      if (c : ℕ) = 0 then (H[r] : ℝ*) else 0 := by
    have hcast {p q : ℕ} [Fact (p = q)] (M : ℝ* ^ (n × p)) :
      (M : ℝ* ^ (n × q)) = Matrix.reindex (Equiv.refl (Fin n)) (finCongr (Fact.out : p = q)) M := by
      obtain rfl : p = q := Fact.out
      ext x y
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_refl]
    rw [hcast (p := 1 + (n ⊓ u - 1)) (q := n ⊓ u)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have htr : ((H : Fin 1 → Fin n → ℝ)ᵀ) r 0 = H[r] := rfl
    split_ifs <;> first | exact congrArg (fun x : ℝ => (x : ℝ*)) htr | rfl | omega
  have hstack (M : ℝ ^ (n × n)) (r : Fin n) (c : Fin (n ⊓ u)) :
    B M r c =
      if h : (r : ℕ) + c < n then ((M r ⟨(r : ℕ) + c, h⟩ : ℝ) : ℝ*) else (-∞ : ℝ*) := by
    unfold B
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : r.val < n - n ⊓ u then
      rw [dite_eq_left hr]
      have hlt : r.val + c.val < n := by have hc := c.isLt; omega
      rw [dite_eq_left hlt]
      rw [GetCast.eq.Get.of.Eq.fun (h := (hfull ⟨r, hr⟩).out)]
      simp only [Fin.cast]
      have hs : (⟨↑↑r, ↑↑r + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
          ⟨((r.val : ℕ) : ℤ), ((r.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [GetSliceFin hs]
      erw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [GetElem.getElem]
      rfl
    else
      rw [dite_eq_right hr]
      have hle : n - n ⊓ u ≤ r.val := Nat.le_of_not_gt hr
      let k : Fin (n ⊓ u) := ⟨r.val - (n - n ⊓ u), by omega⟩
      rw [GetCast.eq.Get.of.Eq.fun (h := (hpad k).out)]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hc : (r : ℕ) + (c : ℕ) < n then
        have hcond : (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (htail k).out)]
        simp only [Fin.cast]
        have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((r.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((n - n ⊓ u + (r.val - (n - n ⊓ u)) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_sub (inf_le_left (a := n) (b := u))]
        rw [GetSliceFin hs]
        erw [Vector.GetGet_Slice.eq.Get_Add.fun]
        simp only [GetElem.getElem]
        have hrow : (⟨n - n ⊓ u + (r.val - (n - n ⊓ u)), by omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          omega
        rw [hrow]
        apply congrArg (fun q => ((M r q : ℝ) : ℝ*))
        apply Fin.ext
        simp
        omega
      else
        have hcond : ¬ (c : ℕ) < n ⊓ u - ((r : ℕ) - (n - n ⊓ u)) := by omega
        rw [dite_eq_right hcond, dite_eq_right hc]
        exact mul_one (-∞ : ℝ*)
  have hb : (Matrix.hstack ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ* ^ (n × 1)) (0 : ℝ* ^ (n × n ⊓ u - 1)) : ℝ* ^ (n × n ⊓ u)) + B A = B (A + H • 1) := by
    ext i j
    dsimp only at hH
    rw [Matrix.add_apply, hH, hstack, hstack]
    if hin : (i : ℕ) + j < n then
      rw [dite_eq_left hin, dite_eq_left hin]
      have hAH : (A + H • 1) i ⟨(i : ℕ) + j, hin⟩ =
          A i ⟨(i : ℕ) + j, hin⟩ + (if ((⟨(i : ℕ) + j, hin⟩ : Fin n) : ℕ) = i then H[i] else 0) :=
        A.Eq_Add_Ite_Get H i ⟨(i : ℕ) + j, hin⟩
      have hte : (if ((⟨(i : ℕ) + j, hin⟩ : Fin n) : ℕ) = i then H[i] else 0) =
          if (j : ℕ) = 0 then H[i] else 0 := by
        if hj0 : (j : ℕ) = 0 then simp [hj0] else simp [hj0]
      rw [hAH, hte]
      split_ifs <;> simp [_root_.add_comm]
    else
      have hj0 : (j : ℕ) ≠ 0 := by
        intro h0
        have := i.isLt
        omega
      rw [dite_eq_right hin, dite_eq_right hin]
      simp [hj0]
  have hnormS (i : Fin n) :
    ((A[i, i:n ⊓ (i + u)] + (H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) =
      ((A + H • 1)[i, i:n ⊓ (i + u)].exp.sum.log : ℝ*) :=
    congrArg (fun x : ℝ => (x : ℝ*)) (congrArg Real.log (congrArg Function.sum (congrArg Function.exp (hnorm i))))
  unfold B at hb
  simp only [hb, hnormS]
  exact upper_triangle (u := u) (A + H • 1)

/--
Biased upper-triangular band-masked softmax in TensorFlow block layout.
The compact scores add the diagonal bias \(H\) on the first column and subtract the window log-sum-exp, matching the [Matrix TensorFlow reassembly](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append.upper_triangle_tf).
-/
@[path]
private lemma biased_upper_triangle_tf
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
-- given
  (A : ℝ ^ (n × n))
  (H : Fin n → ℝ) :
-- imply
  have : Fact (n - (u ⊓ n - 1) + (u ⊓ n - 1) = n) := by
    refine ⟨?_⟩
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : Fact (1 + (u ⊓ n - 1) = u ⊓ n) := by
    refine ⟨?_⟩
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (n - (u ⊓ n - 1)), Fact (Slice.length ⟨i.val, ↑(i.val + u ⊓ n), 1⟩ n = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨↑(n - (u ⊓ n - 1) + i.val), n, 1⟩ n = u ⊓ n - 1 - i.val) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (u ⊓ n - 1 - i.val + (i.val + 1) = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (n - (u ⊓ n - 1)), Fact (i.val + u ⊓ n + (n - i.val - u ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (n - (u ⊓ n - 1) + i.val + (u ⊓ n - 1 - i.val) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨(0 : ℕ), ↑(u ⊓ n - 1 - i.val), 1⟩ (u ⊓ n) = u ⊓ n - 1 - i.val) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := NeZero.pos u
    have := NeZero.pos n
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin n,
      Fact (Slice.length ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
        1 + ((n - i) ⊓ u - 1)) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have hu := NeZero.pos u
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstop, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin n,
      Fact (1 + ((n - i) ⊓ u - 1) =
        Slice.length ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have hu := NeZero.pos u
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstop, LengthSlice.eq.SubMin]
    omega
  let z : ℝ* ^ (n × u ⊓ n) :=
    (Matrix.hstack ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ* ^ (n × 1)) (0 : ℝ* ^ (n × u ⊓ n - 1)) : ℝ* ^ (n × u ⊓ n)) + (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] (((A : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
      ([i < u ⊓ n - 1] ((((A : ℝ* ^ (n × n))[n - (u ⊓ n - 1) + i]'(by have := i.isLt; omega))[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*)) : ℝ* ^ (n × u ⊓ n)) - (([i < n] ((A[i, ((i : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + u)] + (H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  (((A + H • 1 : ℝ ^ (n × n)) : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] ((0 : Fin i → ℝ*) ++ ((z[i]'(by omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - i - u ⊓ n) → ℝ*) : Fin n → ℝ*))
      ([i < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ*) ++ ((z[n - (u ⊓ n - 1) + i]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - i : ℕ)].exp : Fin (u ⊓ n - 1 - i) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro hrows hwidth hFslice hFtrunc hFpad _ _ _ hwin _
  have hu := NeZero.pos u
  let B (A : ℝ ^ (n × n)) : ℝ* ^ (n × u ⊓ n) :=
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] (((A : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
      ([i < u ⊓ n - 1] ((((A : ℝ* ^ (n × n))[n - (u ⊓ n - 1) + i]'(by have := i.isLt; omega))[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
      ℝ* ^ (n × u ⊓ n))
  have hbias (r : Fin n) (t : Fin (Slice.length ⟨((r : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + u), 1⟩ n)) :
    ((H[r] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - r) ⊓ u - 1) → ℝ) : Fin _ → ℝ) :
      Fin (Slice.length ⟨((r : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + u), 1⟩ n) → ℝ) t =
      if (t : ℕ) = 0 then H[r] else 0 := by
    have hlen := (hwin r).out
    have hcastB :=
      Vector.GetCast.eq.Get.of.Eq.fun hlen.symm
        (H[r] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - r) ⊓ u - 1) → ℝ)) t
    rw [hcastB, GetAppend.eq.Ite_Get.fun]
    simp only [Fin.val_cast]
    if h0 : (t : ℕ) < 1 then
      rw [dite_eq_left h0]
      have : (t : ℕ) = 0 := by omega
      simp [this]
    else
      rw [dite_eq_right h0]
      have : (t : ℕ) ≠ 0 := by omega
      simp [this]
  have hsliceWin (i : Fin n) :
    (⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ : Slice) =
      ⟨((i : ℕ) : ℤ), ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ), 1⟩ := by
    rw [Nat.cast_min, Nat.cast_add]
  have hnorm (i : Fin n) :
    A[i, ((i : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + u)] + (H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ) =
      (A + H • 1)[i, i:n ⊓ (i + u)] := by
    funext t
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    have hlen_sub : Slice.length ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n = n ⊓ ((i : ℕ) + u) - i.val := by
      rw [hstop, LengthSlice.eq.SubMin]
      omega
    simp only [Pi.add_apply]
    have ht : (t : ℕ) < n ⊓ ((i : ℕ) + u) - i.val :=
      Nat.lt_of_lt_of_eq t.isLt hlen_sub
    have htn : (i : ℕ) + t < n := by omega
    have hL : A[i].getSliceFin ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ t = A i ⟨(i : ℕ) + t, htn⟩ := by
      rw [GetSliceFin (hsliceWin i)]
      rw [GetGet_Slice.eq.Get_Add.fun]
      rfl
    have hte : (if (⟨(i : ℕ) + t, htn⟩ : Fin n).val = i.val then H[i] else 0) = if (t : ℕ) = 0 then H[i] else 0 := by
      if ht0 : (t : ℕ) = 0 then
        simp [ht0]
      else
        simp [ht0]
    have hR' : (A + H • 1)[i].getSliceFin ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ t = (A + H • 1) i ⟨(i : ℕ) + t, htn⟩ := by
      rw [GetSliceFin (hsliceWin i)]
      rw [GetGet_Slice.eq.Get_Add.fun]
      rfl
    rw [hL, hbias, hR', Matrix.Eq_Add_Ite_Get, hte]
  have hH (r : Fin n) (c : Fin (u ⊓ n)) :
    (Matrix.hstack ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ* ^ (n × 1)) (0 : ℝ* ^ (n × u ⊓ n - 1)) : ℝ* ^ (n × u ⊓ n)) r c =
      if (c : ℕ) = 0 then (H[r] : ℝ*) else 0 := by
    have hcast {p q : ℕ} [Fact (p = q)] (M : ℝ* ^ (n × p)) :
      (M : ℝ* ^ (n × q)) = Matrix.reindex (Equiv.refl (Fin n)) (finCongr (Fact.out : p = q)) M := by
      obtain rfl : p = q := Fact.out
      ext x y
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_refl]
    rw [hcast (p := 1 + (u ⊓ n - 1)) (q := u ⊓ n)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have htr : ((H : Fin 1 → Fin n → ℝ)ᵀ) r 0 = H[r] := rfl
    split_ifs <;> first | exact congrArg (fun x : ℝ => (x : ℝ*)) htr | rfl | omega
  have hstack (M : ℝ ^ (n × n)) (r : Fin n) (c : Fin (u ⊓ n)) :
    B M r c =
      if h : (r : ℕ) + c < n then ((M r ⟨(r : ℕ) + c, h⟩ : ℝ) : ℝ*) else (-∞ : ℝ*) := by
    unfold B
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : (r : ℕ) < n - (u ⊓ n - 1) then
      rw [dite_eq_left hr]
      have hlt : (r : ℕ) + c < n := by
        have := c.isLt
        have := (hFslice ⟨r, hr⟩).out
        omega
      rw [dite_eq_left hlt]
      rw [GetCast.eq.Get.of.Eq.fun (h := (hFslice ⟨r, hr⟩).out)]
      simp only [Fin.cast]
      rw [GetGet_Slice.eq.Get_Add.fun]
      rfl
    else
      rw [dite_eq_right hr]
      have hle : n - (u ⊓ n - 1) ≤ (r : ℕ) := Nat.le_of_not_gt hr
      let k : Fin (u ⊓ n - 1) := ⟨(r : ℕ) - (n - (u ⊓ n - 1)), by have := r.isLt; omega⟩
      have hk : k.val = (r : ℕ) - (n - (u ⊓ n - 1)) := rfl
      have hnk : n - (r : ℕ) = u ⊓ n - 1 - k.val := by
        have := r.isLt
        simp [hk]
        omega
      rw [GetCast.eq.Get.of.Eq.fun (h := (hFpad k).out)]
      simp only [Fin.cast]
      rw [GetAppend.eq.Ite_Get.fun]
      if hc : (r : ℕ) + c < n then
        have hcond : (c : ℕ) < u ⊓ n - 1 - k.val := by
          have := c.isLt
          omega
        rw [dite_eq_left hcond, dite_eq_left hc]
        rw [GetCast.eq.Get.of.Eq.fun (h := (hFtrunc k).out)]
        simp only [Fin.cast]
        rw [GetGet_Slice.eq.Get_Add.fun]
        have hrowNat : n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))) = (r : ℕ) := by omega
        have hfin : (⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))), by have := r.isLt; omega⟩ : Fin n) = r := Fin.ext hrowNat
        change ((M : ℝ* ^ (n × n)) (⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))), by have := r.isLt; omega⟩ : Fin n) ⟨n - (u ⊓ n - 1) + ((r : ℕ) - (n - (u ⊓ n - 1))) + (c : ℕ), by omega⟩) = ((M r ⟨(r : ℕ) + c, hc⟩ : ℝ) : ℝ*)
        rw [hfin]
        apply congrArg (fun q => ((M r q : ℝ) : ℝ*))
        apply Fin.ext
        simp [hrowNat]
      else
        have hcond : ¬ (c : ℕ) < u ⊓ n - 1 - k.val := by
          intro hlt
          exact hc (by omega)
        rw [dite_eq_right hcond, dite_eq_right hc]
        exact mul_one (-∞ : ℝ*)
  have hb : (Matrix.hstack ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ* ^ (n × 1)) (0 : ℝ* ^ (n × u ⊓ n - 1)) : ℝ* ^ (n × u ⊓ n)) + B A = B (A + H • 1) := by
    ext i j
    dsimp only at hH
    rw [Matrix.add_apply, hH, hstack, hstack]
    if hin : (i : ℕ) + j < n then
      rw [dite_eq_left hin, dite_eq_left hin]
      have hAH : (A + H • 1) i ⟨(i : ℕ) + j, hin⟩ =
          A i ⟨(i : ℕ) + j, hin⟩ + (if ((⟨(i : ℕ) + j, hin⟩ : Fin n) : ℕ) = i then H[i] else 0) :=
        A.Eq_Add_Ite_Get H i ⟨(i : ℕ) + j, hin⟩
      have hte : (if ((⟨(i : ℕ) + j, hin⟩ : Fin n) : ℕ) = i then H[i] else 0) =
          if (j : ℕ) = 0 then H[i] else 0 := by
        if hj0 : (j : ℕ) = 0 then simp [hj0] else simp [hj0]
      rw [hAH, hte]
      split_ifs <;> simp [_root_.add_comm]
    else
      have hj0 : (j : ℕ) ≠ 0 := by
        intro h0
        have := i.isLt
        omega
      rw [dite_eq_right hin, dite_eq_right hin]
      simp [hj0]
  have hnormS (i : Fin n) :
    ((A[i, ((i : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + u)] + (H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) =
      ((A + H • 1)[i, i:n ⊓ (i + u)].exp.sum.log : ℝ*) :=
    congrArg (fun x : ℝ => (x : ℝ*)) (congrArg Real.log (congrArg Function.sum (congrArg Function.exp (hnorm i))))
  unfold B at hb
  simp only [hb, hnormS]
  exact upper_triangle_tf (u := u) (A + H • 1)

/-- Biased upper-triangular bilinear attention. Each query scores only the
keys in its forward window. The final stack reads the valid prefix of each
padded row, so padding does not enter the normalization or the output. -/
@[path]
private lemma bilinear_matrix_attention_biased_upper_triangle
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
  {d : ℕ}
-- given
  (Q K : ℝ ^ (n × d))
  (W : ℝ ^ (d × d))
  (H : Fin n → ℝ) :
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
  have : Fact (1 + (n ⊓ u - 1) = n ⊓ u) := ⟨by have := NeZero.pos n; have := NeZero.pos u; omega⟩
  have : ∀ i : Fin n,
      Fact (1 + ((n - i) ⊓ u - 1) =
        Slice.length ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have hu := NeZero.pos u
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstop, LengthSlice.eq.SubMin]
    omega
  let z : ℝ* ^ (n × n ⊓ u) :=
    (Matrix.hstack ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ* ^ (n × 1)) (0 : ℝ* ^ (n × n ⊓ u - 1)) : ℝ* ^ (n × n ⊓ u)) + (Matrix.vstack
      ([i < n - n ⊓ u] ((Q[i] ᵥ* W ᵥ* (K[i:i + n ⊓ u] : Fin (n ⊓ u) → Fin d → ℝ)ᵀ : Fin (n ⊓ u) → ℝ) : Fin (n ⊓ u) → ℝ*))
      ([i < n ⊓ u] (((Q[n - n ⊓ u + i] ᵥ* W ᵥ* (K[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → Fin d → ℝ)ᵀ : Fin (n ⊓ u - i) → ℝ) : Fin (n ⊓ u - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (n ⊓ u) → ℝ*)) :
      ℝ* ^ (n × n ⊓ u)) - (([i < n]
        ((Q[i] ᵥ* W ᵥ* K[i:n ⊓ (i + u)]ᵀ + (H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  (((Q * W * Kᵀ + H • 1 : ℝ ^ (n × n)) : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (Matrix.vstack
      ([i < n - n ⊓ u] ((0 : Fin i → ℝ*) ++ ((z[i]'(by omega)).exp : Fin (n ⊓ u) → ℝ*) ++ (0 : Fin (n - i - n ⊓ u) → ℝ*) : Fin n → ℝ*))
      ([i < n ⊓ u] ((0 : Fin (n - n ⊓ u + i) → ℝ*) ++ ((z[n - n ⊓ u + i]'(by omega))[:n ⊓ u - i].exp : Fin (n ⊓ u - i) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro _ _ hf ht _ _ _ _ _ z
  have hfull (i : Fin (n - n ⊓ u)) :
    (Q[i] ᵥ* W ᵥ* (K[i:i + n ⊓ u] : Fin (n ⊓ u) → Fin d → ℝ)ᵀ : Fin (n ⊓ u) → ℝ) =
      ((Q * W * Kᵀ)[i, i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ) :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength (m := n ⊓ u) (s := ⟨i.val, (i.val : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩) Q K W ⟨i, Nat.lt_of_lt_of_le i.isLt (n.sub_le (n ⊓ u))⟩ (hf i).out
  have htail (i : Fin (n ⊓ u)) :
    (Q[n - n ⊓ u + i] ᵥ* W ᵥ* (K[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → Fin d → ℝ)ᵀ :
      Fin (n ⊓ u - i) → ℝ) =
      ((Q * W * Kᵀ)[n - n ⊓ u + i, n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ) :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength (m := n ⊓ u - i) (s := ⟨(n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + i.val, n, 1⟩) Q K W ⟨n - n ⊓ u + i, by omega⟩ (ht i).out
  have hwin (i : Fin n) :
    Q[i] ᵥ* W ᵥ* K[i:n ⊓ (i + u)]ᵀ = (Q * W * Kᵀ)[i, i:n ⊓ (i + u)] :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul Q K W i ⟨i.val, (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩
  have hfull' (i : Fin (n - n ⊓ u)) :
    ((Q[i] ᵥ* W ᵥ* (K[i:i + n ⊓ u] : Fin (n ⊓ u) → Fin d → ℝ)ᵀ : Fin (n ⊓ u) → ℝ) : Fin (n ⊓ u) → ℝ*) =
      ((((Q * W * Kᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ*) := by
    rw [hfull]
    funext k
    simp only [GetElem.getElem]
    erw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals first | exact (hf i).out | dsimp [Function.getSliceFin]
  have htail' (i : Fin (n ⊓ u)) :
    ((Q[n - n ⊓ u + i] ᵥ* W ᵥ* (K[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → Fin d → ℝ)ᵀ : Fin (n ⊓ u - i) → ℝ) : Fin (n ⊓ u - i) → ℝ*) =
      ((((Q * W * Kᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n))[n - n ⊓ u + i]'(by have := i.isLt; have := inf_le_left (a := n) (b := u); omega))[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ*) := by
    rw [htail]
    funext k
    simp only [GetElem.getElem]
    erw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals first | exact (ht i).out | dsimp [Function.getSliceFin]
  dsimp only [z]
  have htop :
    ([i < n - n ⊓ u] ((Q[i] ᵥ* W ᵥ* (K[i:i + n ⊓ u] : Fin (n ⊓ u) → Fin d → ℝ)ᵀ : Fin (n ⊓ u) → ℝ) : Fin (n ⊓ u) → ℝ*) :
      ℝ* ^ (n - n ⊓ u × n ⊓ u)) =
    ([i < n - n ⊓ u] ((((Q * W * Kᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ*) :
      ℝ* ^ (n - n ⊓ u × n ⊓ u)) := by
    ext i k
    exact congrFun (hfull' i) k
  have hbot :
    ([i < n ⊓ u] (((Q[n - n ⊓ u + i] ᵥ* W ᵥ* (K[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → Fin d → ℝ)ᵀ : Fin (n ⊓ u - i) → ℝ) : Fin (n ⊓ u - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (n ⊓ u) → ℝ*) :
      ℝ* ^ (n ⊓ u × n ⊓ u)) =
    ([i < n ⊓ u] (((((Q * W * Kᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n))[n - n ⊓ u + i]'(by have := i.isLt; have := inf_le_left (a := n) (b := u); omega))[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (n ⊓ u) → ℝ*) :
      ℝ* ^ (n ⊓ u × n ⊓ u)) := by
    ext i k
    simp only [Matrix.of_apply]
    rw [← htail']
  simp only [htop, hbot]
  simp_rw [hwin]
  exact biased_upper_triangle (u := u) (Q * W * Kᵀ) H

/-- TensorFlow keeps the last full query window in the first stack.
Only the valid prefix of each shorter row contributes to the output. -/
@[path]
private lemma bilinear_matrix_attention_biased_upper_triangle_tf
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
  {d : ℕ}
-- given
  (Q K : ℝ ^ (n × d))
  (W : ℝ ^ (d × d))
  (H : Fin n → ℝ) :
-- imply
  have : Fact (n - (u ⊓ n - 1) + (u ⊓ n - 1) = n) := by
    refine ⟨?_⟩
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : Fact (1 + (u ⊓ n - 1) = u ⊓ n) := by
    refine ⟨?_⟩
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (n - (u ⊓ n - 1)), Fact (Slice.length ⟨i.val, ↑(i.val + u ⊓ n), 1⟩ n = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨↑(n - (u ⊓ n - 1) + i.val), n, 1⟩ n = u ⊓ n - 1 - i.val) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (u ⊓ n - 1 - i.val + (i.val + 1) = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (n - (u ⊓ n - 1)), Fact (i.val + u ⊓ n + (n - i.val - u ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (n - (u ⊓ n - 1) + i.val + (u ⊓ n - 1 - i.val) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := u) (b := n)
    have := NeZero.pos u
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨(0 : ℕ), ↑(u ⊓ n - 1 - i.val), 1⟩ (u ⊓ n) = u ⊓ n - 1 - i.val) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := NeZero.pos u
    have := NeZero.pos n
    rw [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin n,
      Fact (Slice.length ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
        1 + ((n - i) ⊓ u - 1)) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have hu := NeZero.pos u
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstop, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin n,
      Fact (1 + ((n - i) ⊓ u - 1) =
        Slice.length ⟨((i : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have hu := NeZero.pos u
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstop, LengthSlice.eq.SubMin]
    omega
  let z : ℝ* ^ (n × u ⊓ n) :=
    (Matrix.hstack ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ* ^ (n × 1)) (0 : ℝ* ^ (n × u ⊓ n - 1)) : ℝ* ^ (n × u ⊓ n)) + (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] ((Q[i] ᵥ* W ᵥ* (K[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → Fin d → ℝ)ᵀ : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
      ([i < u ⊓ n - 1] (((Q[n - (u ⊓ n - 1) + i] ᵥ* W ᵥ* (K[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → Fin d → ℝ)ᵀ : Fin (u ⊓ n - 1 - i) → ℝ) : Fin (u ⊓ n - 1 - i) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*)) : ℝ* ^ (n × u ⊓ n)) - (([i < n]
        ((Q[i] ᵥ* W ᵥ* K[i:n ⊓ (i + u)]ᵀ + (H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  (((Q * W * Kᵀ + H • 1 : ℝ ^ (n × n)) : ℝ* ^ (n × n)) + (((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] ((0 : Fin i → ℝ*) ++ ((z[i]'(by omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - i - u ⊓ n) → ℝ*) : Fin n → ℝ*))
      ([i < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ*) ++ ((z[n - (u ⊓ n - 1) + i]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - i : ℕ)].exp : Fin (u ⊓ n - 1 - i) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) := by
-- proof
  intro _ _ hf ht _ _ _ _ _ _ z
  have hfull (i : Fin (n - (u ⊓ n - 1))) :
    (Q[i] ᵥ* W ᵥ* (K[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → Fin d → ℝ)ᵀ : Fin (u ⊓ n) → ℝ) =
      ((Q * W * Kᵀ)[i, i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ) :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength (m := u ⊓ n)
      (s := ⟨i.val, ↑(i.val + u ⊓ n), 1⟩) Q K W ⟨i, by omega⟩ (hf i).out
  have htail (i : Fin (u ⊓ n - 1)) :
    (Q[n - (u ⊓ n - 1) + i] ᵥ* W ᵥ* (K[(n - (u ⊓ n - 1) + i : ℕ):n] :
      Fin (u ⊓ n - 1 - i) → Fin d → ℝ)ᵀ : Fin (u ⊓ n - 1 - i) → ℝ) =
      ((Q * W * Kᵀ)[n - (u ⊓ n - 1) + i, (n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → ℝ) :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength (m := u ⊓ n - 1 - i)
      (s := ⟨↑(n - (u ⊓ n - 1) + i.val), n, 1⟩) Q K W ⟨n - (u ⊓ n - 1) + i, by omega⟩ (ht i).out
  have hwin (i : Fin n) :
    Q[i] ᵥ* W ᵥ* K[i:n ⊓ (i + u)]ᵀ = (Q * W * Kᵀ)[i, i:n ⊓ (i + u)] :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul Q K W i ⟨i.val, (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩
  have hfull' (i : Fin (n - (u ⊓ n - 1))) :
    ((Q[i] ᵥ* W ᵥ* (K[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → Fin d → ℝ)ᵀ : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*) =
      ((((Q * W * Kᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*) := by
    rw [hfull]
    funext k
    simp only [GetElem.getElem]
    erw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals first | exact (hf i).out | dsimp [Function.getSliceFin]
  have htail' (i : Fin (u ⊓ n - 1)) :
    ((Q[n - (u ⊓ n - 1) + i] ᵥ* W ᵥ* (K[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → Fin d → ℝ)ᵀ : Fin (u ⊓ n - 1 - i) → ℝ) : Fin (u ⊓ n - 1 - i) → ℝ*) =
      ((((Q * W * Kᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n))[n - (u ⊓ n - 1) + i]'(by have := i.isLt; omega))[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → ℝ*) := by
    rw [htail]
    funext k
    simp only [GetElem.getElem]
    erw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals first | exact (ht i).out | dsimp [Function.getSliceFin]
  dsimp only [z]
  have htop :
    ([i < n - (u ⊓ n - 1)] ((Q[i] ᵥ* W ᵥ* (K[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → Fin d → ℝ)ᵀ : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*) :
      ℝ* ^ (n - (u ⊓ n - 1) × u ⊓ n)) =
    ([i < n - (u ⊓ n - 1)] ((((Q * W * Kᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*) :
      ℝ* ^ (n - (u ⊓ n - 1) × u ⊓ n)) := by
    ext i k
    exact congrFun (hfull' i) k
  have hbot :
    ([i < u ⊓ n - 1] (((Q[n - (u ⊓ n - 1) + i] ᵥ* W ᵥ* (K[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → Fin d → ℝ)ᵀ : Fin (u ⊓ n - 1 - i) → ℝ) : Fin (u ⊓ n - 1 - i) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*) :
      ℝ* ^ (u ⊓ n - 1 × u ⊓ n)) =
    ([i < u ⊓ n - 1] (((((Q * W * Kᵀ : ℝ ^ (n × n)) : ℝ* ^ (n × n))[n - (u ⊓ n - 1) + i]'(by have := i.isLt; omega))[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*) :
      ℝ* ^ (u ⊓ n - 1 × u ⊓ n)) := by
    ext i k
    simp only [Matrix.of_apply]
    rw [← htail']
  simp only [htop, hbot]
  simp_rw [hwin]
  exact biased_upper_triangle_tf (u := u) (Q * W * Kᵀ) H


-- created on 2022-01-02
-- updated on 2027-01-01
