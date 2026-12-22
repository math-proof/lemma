import Def.Matrix_Fin.FunctionFinS
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append
import Lemma.Hyperreal.Lt.of.XEqCoe.XEqCoe.Lt
open Hyperreal (coe_eq_coe coe_le_coe coe_lt_omega coe_neg)
open List Matrix Vector
open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma first_max
  [NeZero n]
-- given
  (x : Fin n → ℝ*) :
-- imply
  (∀ j : Fin n, x[j] ≤ x[x.Argmax]) ∧
    ∀ i : Fin n, (∀ j : Fin n, x[j] ≤ x[i]) → x.Argmax ≤ i := by
-- proof
  have h : x.Argmax ∈ Finset.univ.filter fun i : Fin n => ∀ j : Fin n, x[j] ≤ x[i] :=
    Finset.min'_mem _ _
  exact ⟨(Finset.mem_filter.mp h).2, fun i hi =>
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)⟩

/-- Causal-window argmax after TensorFlow block softmax. Left padding by negative infinity preserves the first maximizing key. -/
@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n - 1 + (n + 1 - l ⊓ n) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i.val + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (l ⊓ n - i - 1 + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact (Slice.length ⟨(i.val : ℤ), ((i.val + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := inf_le_right (a := l) (b := n)
    omega
  have : NeZero (l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  let z : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ (((A : ℝ* ^ [n, n])[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n + 1 - l ⊓ n] (((A : ℝ* ^ [n, n])[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) - (([i < n] (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ([i < n] (((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax.argmax₁[i] : ℤ)) - [i < n] (i : ℤ) =
    ([i < n] (z.argmax₁[i] : ℤ)) + 1 - ((l ⊓ n : ℕ) : ℤ) := by
-- proof
  intro hrows hp ha hw _ z
  have hL : l ⊓ n ≤ n := inf_le_right
  have : NeZero (l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have hblock :=
    Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.lower_triangle_tf
      (n := n) (l := l) A
  let zM : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ (((A : ℝ* ^ [n, n])[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n + 1 - l ⊓ n] (((A : ℝ* ^ [n, n])[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) - ([i < n] ((1 : Fin (l ⊓ n) → ℝ*) * (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  have hz_eq : z = zM := by
    ext r c
    have sub_get (M : ℝ* ^ [n, l ⊓ n]) (v : Fin n → Fin 1 → ℝ*) (i : Fin n) (j : Fin (l ⊓ n)) :
      (M - v) i j = M i j - v i 0 := rfl
    have sub_getM (M : ℝ* ^ [n, l ⊓ n]) (i : Fin n) (j : Fin (l ⊓ n)) :
      (M - ([t < n] ((1 : Fin (l ⊓ n) → ℝ*) * (A[t, (t + 1 - l ⊓ n : ℕ):t + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])) i j =
        M i j - (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*) := by
      change M i j - ((1 : Fin (l ⊓ n) → ℝ*) * (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*)) j =
        M i j - (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*)
      exact congrArg (fun x => M i j - x) (one_mul (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*))
    unfold z zM
    rw [sub_get, sub_getM]
    rfl
  have hFslice : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have hFleft : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) + 1 + (n - i - 1) = n) := fun i =>
    ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have hFright : ∀ i : Fin (n + 1 - l ⊓ n), Fact ((i : ℕ) + l ⊓ n + (n - i - l ⊓ n) = n) := fun i =>
    ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := hFslice
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) + 1 + (n - i - 1) = n) := hFleft
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact ((i : ℕ) + l ⊓ n + (n - i - l ⊓ n) = n) := hFright
  let scatter : ℝ* ^ [n, n] :=
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - i - 1) → ℝ*) : Fin n → ℝ*))
      ([i < n + 1 - l ⊓ n]
        ((0 : Fin i → ℝ*) ++ (z[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n])
  have hblockz :
    ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
      scatter := by
    unfold scatter
    rwa [hz_eq]
  have entry (i : Fin n) (k : Fin (l ⊓ n)) :
    z i k =
      (if h : l ⊓ n ≤ i.val + 1 + k.val then
        ↑(A[i][i.val + 1 + k.val - l ⊓ n]'(by have := k.isLt; have := i.isLt; omega))
      else -∞) -
      (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*) := by
    unfold z
    have sub_get (M : ℝ* ^ [n, l ⊓ n]) (v : Fin n → Fin 1 → ℝ*) (r : Fin n) (c : Fin (l ⊓ n)) :
      (M - v) r c = M r c - v r 0 := rfl
    rw [sub_get, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    congr 1
    ·
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      split
      all_goals
        simp only [GetElem.getElem]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
      all_goals try rw [Vector.GetAppend.eq.Ite_Get.fun]
      all_goals try simp only [Fin.val_cast]
      all_goals try split_ifs
      all_goals try omega
      all_goals try rw [Vector.GetCast.eq.Get.of.Eq.fun]
      all_goals try erw [Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := i.val + 1)]
      all_goals try rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      all_goals try exact mul_one (-∞ : ℝ*)
      all_goals try rw [← Nat.cast_zero (R := ℤ)]
      all_goals try rw [LengthSlice.eq.SubMin]
      all_goals try omega
      all_goals
        try simp only [Matrix.of_apply, Fin.val_cast]
        congr 2 <;> apply Fin.ext <;> simp <;> omega
  have hscat_bound (i j : Fin n)
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1)) :
    l ⊓ n + j.val - i - 1 < l ⊓ n := by
    have := i.isLt
    have := j.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := hL
    simp only [Set.mem_Ioo] at hj
    omega
  have hscat (i j : Fin n) :
    scatter i j =
      if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
        (z i ⟨l ⊓ n + j.val - i - 1, hscat_bound i j hj⟩).exp
      else
        0 := by
    unfold scatter
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hi : i.val < l ⊓ n - 1 then
      have : Fact ((i : ℕ) + 1 + (n - i - 1) = n) := hFleft ⟨i.val, hi⟩
      rw [dite_eq_left hi]
      rw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      rotate_left
      · exact (hFleft ⟨i.val, hi⟩).out
      if hjL : j.val < i.val + 1 then
        have hlen : Slice.length ⟨((l ⊓ n - i.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i.val + 1 :=
          (hFslice ⟨i.val, hi⟩).out
        rw [dite_eq_left (by omega)]
        simp only [Function.exp, Exp.exp]
        erw [Vector.GetCast.eq.Get.of.Eq.fun (h := hlen)]
        simp only [Fin.cast]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        have hmem : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          have := i.isLt
          have := j.isLt
          have := NeZero.pos l
          have := hL
          omega
        rw [dite_eq_left hmem]
        have hrow : (⟨i.val, by have := i.isLt; have := hL; have := hi; omega⟩ : Fin n) = i := Fin.ext rfl
        simp only [GetElem.getElem]
        rw [hrow]
        apply congrArg Hyperreal.exp
        apply congrArg (z i)
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        omega
      else
        rw [dite_eq_right (by have := (hFslice ⟨i.val, hi⟩).out; omega)]
        have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          have := i.isLt
          have := j.isLt
          omega
        rw [dite_eq_right hmem]
        simp
    else
      have hi' : i.val - (l ⊓ n - 1) < n + 1 - l ⊓ n := by
        have := i.isLt
        have := hL
        have := NeZero.pos l
        have := NeZero.pos n
        omega
      have : Fact (i.val - (l ⊓ n - 1) + l ⊓ n + (n - (i.val - (l ⊓ n - 1)) - l ⊓ n) = n) :=
        hFright ⟨i.val - (l ⊓ n - 1), hi'⟩
      have : Fact (i.val - (l ⊓ n - 1) + l ⊓ n = i.val + 1) := by
        refine ⟨?_⟩
        have := Nat.le_of_not_gt hi
        have := NeZero.pos l
        have := NeZero.pos n
        omega
      rw [dite_eq_right hi]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      rotate_left
      · exact (hFright ⟨i.val - (l ⊓ n - 1), hi'⟩).out
      if hjR : j.val < i.val + 1 then
        have hjR' : j.val < i.val - (l ⊓ n - 1) + l ⊓ n := by
          have := Nat.le_of_not_gt hi
          have := NeZero.pos l
          have := NeZero.pos n
          omega
        rw [dite_eq_left hjR']
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        simp only [Fin.cast]
        if hjL : j.val < i.val - (l ⊓ n - 1) then
          rw [dite_eq_left hjL]
          have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
            simp only [Set.mem_Ioo]
            have := i.isLt
            have := NeZero.pos l
            have := hL
            have := Nat.le_of_not_gt hi
            omega
          rw [dite_eq_right hmem]
          simp
        else
          have hjL' : ¬ j.val < i.val - (l ⊓ n - 1) := hjL
          rw [dite_eq_right hjL']
          simp only [Function.exp, Exp.exp]
          have hmem : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
            simp only [Set.mem_Ioo]
            have := i.isLt
            have := j.isLt
            have := NeZero.pos l
            have := hL
            omega
          rw [dite_eq_left hmem]
          have hrow : (⟨i.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := i.isLt; have := hL; omega⟩ : Fin n) = i := by
            apply Fin.ext
            simp
            have := hL
            have := Nat.le_of_not_gt hi
            have := NeZero.pos l
            have := NeZero.pos n
            omega
          simp only [GetElem.getElem]
          rw [hrow]
          apply congrArg Hyperreal.exp
          apply congrArg (z i)
          apply Fin.ext
          simp
          have := Nat.le_of_not_gt hi
          have := Nat.le_of_not_gt hjL
          have := NeZero.pos l
          have := hL
          omega
      else
        have hjR' : ¬ j.val < i.val - (l ⊓ n - 1) + l ⊓ n := by
          have := Nat.le_of_not_gt hjR
          have := Nat.le_of_not_gt hi
          have := NeZero.pos l
          have := NeZero.pos n
          omega
        rw [dite_eq_right hjR']
        have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          have := i.isLt
          have := j.isLt
          omega
        rw [dite_eq_right hmem]
        simp
  have hpos (i : Fin n) : 0 < A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum := by
    have h := Matrix.Lt0SumExpGet (l := l) (u := 1) A i
    have hs : (⟨((i.val + 1 - l : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i.val + 1 - l ⊓ n : ℕ) : ℤ), ((i.val + 1 : ℕ) : ℤ), 1⟩ := by
      have hstart : i.val + 1 - l = i.val + 1 - l ⊓ n := by
        have := i.isLt
        have := NeZero.pos l
        have := hL
        have := NeZero.pos n
        omega
      have hstop : n ⊓ (i.val + 1) = i.val + 1 := Nat.min_eq_right (by have := i.isLt; omega)
      rw [hstart]
      congr 1
      exact_mod_cast hstop
    change 0 < Function.sum (Function.exp (A[i].getSliceFin ⟨((i.val + 1 - l ⊓ n : ℕ) : ℤ), ((i.val + 1 : ℕ) : ℤ), 1⟩))
    rwa [← hs]
  have hwin (i j : Fin n) :
    (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) ↔
      i.val + 1 - l ⊓ n ≤ j.val ∧ j.val ≤ i.val := by
    simp only [Set.mem_Ioo]
    have := i.isLt
    have := j.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := hL
    constructor <;> intro h <;> omega
  let w (i j : Fin n) : ℝ :=
    if (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
      Real.exp A[i][j] / A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum
    else
      0
  have hscatter_coe (i j : Fin n) : scatter i j = (w i j : ℝ*) := by
    rw [hscat]
    unfold w
    split_ifs with hj
    ·
      have hk : l ⊓ n ≤ i.val + 1 + (l ⊓ n + j.val - i.val - 1) := by
        have := hscat_bound i j hj
        omega
      rw [entry, dite_eq_left hk]
      have hcol : i.val + 1 + (l ⊓ n + j.val - i.val - 1) - l ⊓ n = j.val := by
        have := hscat_bound i j hj
        have := i.isLt
        have := j.isLt
        have := NeZero.pos l
        have := NeZero.pos n
        have := hL
        have hj' := (hwin i j).mp hj
        omega
      simp only [hcol]
      have hcoe (x : ℝ) : Hyperreal.exp (x : ℝ*) = (Real.exp x : ℝ*) := rfl
      rw [← Hyperreal.coe_sub, hcoe, Real.exp_sub, Real.exp_log (hpos i)]
      rfl
    ·
      rfl
  have hsoft (i j : Fin n) :
    (((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax i j) ≈
      (w i j : ℝ*) :=
    (hblockz i j).trans (Hyperreal.XEq.of.Eq (hscatter_coe i j))
  have hw_pos (i j : Fin n)
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1)) :
    0 < w i j := by
    unfold w
    rw [ite_eq_left hj]
    exact div_pos (Real.exp_pos _) (hpos i)
  have hw_eq (i j k : Fin n)
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1))
    (hk : (k : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1))
    (h : w i j = w i k) :
    A[i][j] = A[i][k] := by
    unfold w at h
    rw [ite_eq_left hj, ite_eq_left hk] at h
    exact Real.exp_injective ((div_left_inj' (hpos i).ne').mp h)
  funext i
  let s := ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax i
  have hsj (j : Fin n) : s j ≈ (w i j : ℝ*) := hsoft i j
  have hdiag : (i : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
    simp only [Set.mem_Ioo]
    have := NeZero.pos l
    omega
  have hmax_s : ∀ j : Fin n, w i j ≤ w i s.Argmax := by
    intro j
    by_contra h
    exact not_lt_of_ge ((first_max s).1 j)
      (Hyperreal.Lt.of.XEqCoe.XEqCoe.Lt (hsj s.Argmax) (hsj j) (lt_of_not_ge h))
  have hmem_s : (s.Argmax : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
    by_contra h
    have hw0 : w i s.Argmax = 0 := by
      unfold w
      rw [ite_eq_right h]
    have := hmax_s i
    have := hw_pos i i hdiag
    linarith
  have hfirst_s (j : Fin n)
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1))
    (heq : w i j = w i s.Argmax) :
    s.Argmax ≤ j := by
    have hscore : A[i][j] = A[i][s.Argmax] := hw_eq i j s.Argmax hj hmem_s heq
    refine (first_max s).2 j fun t => ((first_max s).1 t).trans_eq ?_
    have hsame (a b : Fin n)
      (ha : (a : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1))
      (hb : (b : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1))
      (heq : A[i][a] = A[i][b]) :
      s a = s b := by
      simp only [s, Matrix.softmax, Matrix.of_apply, Function.softmax, Exp.exp]
      refine congrArg₂ (fun x y : ℝ* => x / y) ?_ rfl
      refine congrArg (fun x : ℝ* => x.exp) ?_
      simp only [Matrix.add_apply, Matrix.mul_scalar_apply, Matrix.sub_apply,
        Matrix.band_part, Matrix.of_apply, Nat.cast_one, one_dvd, and_true]
      have ha' := (hwin i a).mp ha
      have hb' := (hwin i b).mp hb
      have haif : -((l - 1 : ℕ) : ℤ) ≤ (a : ℤ) - (i : ℤ) ∧ (a : ℤ) - (i : ℤ) ≤ ((0 : ℕ) : ℤ) := by
        have := ha'
        have := NeZero.pos l
        have := hL
        constructor <;> omega
      have hbif : -((l - 1 : ℕ) : ℤ) ≤ (b : ℤ) - (i : ℤ) ∧ (b : ℤ) - (i : ℤ) ≤ ((0 : ℕ) : ℤ) := by
        have := hb'
        have := NeZero.pos l
        have := hL
        constructor <;> omega
      rw [ite_eq_left haif, ite_eq_left hbif]
      simp [show A i a = A i b from heq]
    exact (hsame j s.Argmax hj hmem_s hscore).symm
  let k0 : Fin (l ⊓ n) := ⟨l ⊓ n + s.Argmax.val - i.val - 1, hscat_bound i s.Argmax hmem_s⟩
  have hz_k0 : z i k0 =
      ↑A[i][s.Argmax] - (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*) := by
    rw [entry]
    have hsum : i.val + 1 ≤ s.Argmax.val + l ⊓ n :=
      Nat.sub_le_iff_le_add.mp ((hwin i s.Argmax).mp hmem_s).1
    have hk0add0 : k0.val + (i.val + 1) = l ⊓ n + s.Argmax.val := by
      change l ⊓ n + s.Argmax.val - i.val - 1 + (i.val + 1) = l ⊓ n + s.Argmax.val
      rw [Nat.sub_sub]
      exact Nat.sub_add_cancel (by simpa [Nat.add_comm] using hsum)
    have hk : l ⊓ n ≤ i.val + 1 + k0.val := by
      rw [Nat.add_comm, hk0add0]
      exact Nat.le_add_right _ _
    rw [dite_eq_left hk]
    refine congrArg (fun x : ℝ* => x - _) (congrArg (fun t : ℝ => (t : ℝ*)) (congrArg A[i] (Fin.ext ?_)))
    change i.val + 1 + k0.val - l ⊓ n = s.Argmax.val
    exact Nat.sub_eq_of_eq_add (by rw [Nat.add_comm (i.val + 1), hk0add0, Nat.add_comm, Nat.add_comm])
  have hpad (k : Fin (l ⊓ n)) (hk : ¬ l ⊓ n ≤ i.val + 1 + k.val) : z i k < z i k0 := by
    rw [entry, dite_eq_right hk, hz_k0]
    refine sub_lt_sub_right ?_ _
    have h' := coe_lt_omega (-A[i][s.Argmax])
    rw [coe_neg] at h'
    exact neg_lt.mp h'
  have hmax_z : ∀ k : Fin (l ⊓ n), z i k ≤ z i k0 := by
    intro k
    if hk : l ⊓ n ≤ i.val + 1 + k.val then
      let j : Fin n := ⟨i.val + 1 + k.val - l ⊓ n, by have := k.isLt; have := i.isLt; omega⟩
      have hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
        rw [hwin]
        have := k.isLt
        have := i.isLt
        have := hL
        have := NeZero.pos l
        have := NeZero.pos n
        have := hk
        have hjadd : j.val + l ⊓ n = i.val + 1 + k.val := by
          change i.val + 1 + k.val - l ⊓ n + l ⊓ n = i.val + 1 + k.val
          exact Nat.sub_add_cancel hk
        constructor
        ·
          exact Nat.sub_le_iff_le_add.mpr (by rw [hjadd]; omega)
        ·
          have : j.val + l ⊓ n ≤ i.val + l ⊓ n := by
            rw [hjadd]
            have := k.isLt
            omega
          exact Nat.le_of_add_le_add_right this
      have hle : w i j ≤ w i s.Argmax := hmax_s j
      have hA : A[i][j] ≤ A[i][s.Argmax] := by
        have hwj := hw_pos i j hj
        have hws := hw_pos i s.Argmax hmem_s
        unfold w at hle
        rw [ite_eq_left hj, ite_eq_left hmem_s] at hle
        exact Real.exp_le_exp.mp ((div_le_div_iff_of_pos_right (hpos i)).mp hle)
      rw [entry, dite_eq_left hk, hz_k0]
      exact sub_le_sub_right (coe_le_coe.mpr hA) _
    else
      exact (hpad k hk).le
  have hfirst_z : ∀ k : Fin (l ⊓ n), (∀ t, z i t ≤ z i k) → k0 ≤ k := by
    intro k hkmax
    if hk : l ⊓ n ≤ i.val + 1 + k.val then
      let j : Fin n := ⟨i.val + 1 + k.val - l ⊓ n, by have := k.isLt; have := i.isLt; omega⟩
      have hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
        rw [hwin]
        have := k.isLt
        have := i.isLt
        have := hL
        have := NeZero.pos l
        have := NeZero.pos n
        have := hk
        have hjadd : j.val + l ⊓ n = i.val + 1 + k.val := by
          change i.val + 1 + k.val - l ⊓ n + l ⊓ n = i.val + 1 + k.val
          exact Nat.sub_add_cancel hk
        constructor
        ·
          exact Nat.sub_le_iff_le_add.mpr (by rw [hjadd]; omega)
        ·
          have : j.val + l ⊓ n ≤ i.val + l ⊓ n := by
            rw [hjadd]
            have := k.isLt
            omega
          exact Nat.le_of_add_le_add_right this
      have hzj : z i k = ↑A[i][j] - (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*) := by
        rw [entry, dite_eq_left hk]
        congr 2
      have hAeq : A[i][j] = A[i][s.Argmax] := by
        have h1 : z i k ≤ z i k0 := hmax_z k
        have h2 : z i k0 ≤ z i k := hkmax k0
        have := le_antisymm h1 h2
        rw [hzj, hz_k0] at this
        exact coe_eq_coe.mp (sub_left_inj.mp this)
      have hwEq : w i j = w i s.Argmax := by
        unfold w
        rw [ite_eq_left hj, ite_eq_left hmem_s, hAeq]
      have hle_j : s.Argmax ≤ j := hfirst_s j hj hwEq
      have hjadd : j.val + l ⊓ n = i.val + 1 + k.val := by
        change i.val + 1 + k.val - l ⊓ n + l ⊓ n = i.val + 1 + k.val
        exact Nat.sub_add_cancel hk
      have hk0add : k0.val + (i.val + 1) = l ⊓ n + s.Argmax.val := by
        have hsum : i.val + 1 ≤ s.Argmax.val + l ⊓ n :=
          Nat.sub_le_iff_le_add.mp ((hwin i s.Argmax).mp hmem_s).1
        change l ⊓ n + s.Argmax.val - i.val - 1 + (i.val + 1) = l ⊓ n + s.Argmax.val
        rw [Nat.sub_sub]
        exact Nat.sub_add_cancel (by simpa [Nat.add_comm] using hsum)
      have : k0.val + (i.val + 1) ≤ k.val + (i.val + 1) := by
        rw [hk0add, Nat.add_comm (l ⊓ n)]
        have : s.Argmax.val + l ⊓ n ≤ j.val + l ⊓ n := Nat.add_le_add_right hle_j _
        rw [hjadd] at this
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
      exact Nat.le_of_add_le_add_right this
    else
      exact False.elim (not_le_of_gt (hpad k hk) (hkmax k0))
  have hz_arg : (z i).Argmax = k0 :=
    le_antisymm ((first_max (z i)).2 k0 hmax_z) (hfirst_z _ (first_max (z i)).1)
  change (s.Argmax.val : ℤ) - i.val = ((z i).Argmax.val : ℤ) + 1 - ((l ⊓ n : ℕ) : ℤ)
  rw [hz_arg]
  have hsum : i.val + 1 ≤ s.Argmax.val + l ⊓ n :=
    Nat.sub_le_iff_le_add.mp ((hwin i s.Argmax).mp hmem_s).1
  have hk0 : k0.val + (i.val + 1) = l ⊓ n + s.Argmax.val := by
    change l ⊓ n + s.Argmax.val - i.val - 1 + (i.val + 1) = l ⊓ n + s.Argmax.val
    rw [Nat.sub_sub]
    exact Nat.sub_add_cancel (by simpa [Nat.add_comm] using hsum)
  have : (s.Argmax.val : ℤ) = (k0.val : ℤ) + 1 + i.val - (l ⊓ n : ℤ) := by
    have := congrArg (fun t : ℕ => (t : ℤ)) hk0
    omega
  omega


-- created on 2021-12-16
-- updated on 2026-12-22
