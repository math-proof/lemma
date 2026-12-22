import Lemma.Fin.LtSubAddVal_Min
import Lemma.Fin.LtVal
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexReflFin_FinCongr.Eq
import Lemma.Matrix.VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Lemma.Vector.GetSliceFin
import Lemma.Matrix.Eq_Add_Ite_Get
open Matrix Hyperreal List Vector Fin Set
open scoped Matrix Transpose
set_option maxHeartbeats 950000


/--
Causal band-masked softmax in PyTorch block layout. Each query attends to
itself and the previous \(l-1\) keys. The compact block stores those
normalized weights, left-padded on the early rows, and the two stacks scatter
them back onto the lower triangle. The window start is the ReLU of
\(i+1-l\), matching the
[Matrix TensorFlow reassembly](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.tf)
on the same band.
-/
@[path]
private lemma main
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) < n) := fun i => ⟨Nat.lt_of_lt_of_le i.isLt inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    have hs : (⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - 1 - (i : ℕ) + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + l ⊓ n < n) := fun i => ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨(((i : ℕ) + 1 : ℕ) : ℤ), (((i : ℕ) + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨(i + 1 - l : ℕ), ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n)) := by
    intro i
    refine ⟨?_⟩
    have hstart : ((i + 1 - l : ℕ) : ℤ) = ((i.val + 1 - l ⊓ n : ℕ) : ℤ) := by
      have := i.isLt
      have := inf_le_right (a := l) (b := n)
      have := NeZero.pos l
      have := NeZero.pos n
      omega
    have hs : (⟨(i + 1 - l : ℕ), ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i.val + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstart]
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) + 1 + (n - 1 - i) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + 1 + l ⊓ n + (n - 1 - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos l; have := NeZero.pos n; omega⟩
  let z : ℝ ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ ((A[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:i + 1].exp : Fin (i + 1) → ℝ) : Fin (l ⊓ n) → ℝ))
      ([i < n - l ⊓ n] ((A[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1].exp : Fin (l ⊓ n) → ℝ)) :
      ℝ ^ [n, l ⊓ n]) / (([i < n] A[i, (i + 1 - l : ℕ):(i : ℤ) + 1].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < l ⊓ n]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ) ++ (0 : Fin (n - 1 - i) → ℝ) : Fin n → ℝ))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ) ++ (z[i + l ⊓ n]'(by have := i.isLt; omega) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - 1 - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) := by
-- proof
  intro hFrows hFn hFpref hFpad hFrow hFwin hFden hFslice hFleft hFright z i j
  have hL : l ⊓ n ≤ n := inf_le_right
  have hrows : l ⊓ n + (n - l ⊓ n) = n := Nat.add_sub_of_le inf_le_right
  have hstart (r : Fin n) : ((r + 1 - l : ℕ) : ℤ) = ((r.val + 1 - l ⊓ n : ℕ) : ℤ) := by
    have := r.isLt
    have := NeZero.pos l
    have := hL
    have := NeZero.pos n
    omega
  have hstop (r : Fin n) : (n : ℤ) ⊓ ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by
    have hmin : n ⊓ (r + 1) = r + 1 := Nat.min_eq_right (by have := r.isLt; omega)
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
  have hden (r : Fin n) :
    A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum =
      A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum := by
    have hs : (⟨(r + 1 - l : ℕ), (r : ℤ) + 1, 1⟩ : Slice) =
        ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ := by
      rw [hstart, hstop]
      congr 1
    simp only [GetElem.getElem]
    rw [hs]
  have div_get (M : ℝ ^ [n, l ⊓ n]) (v : Fin n → ℝ) (r : Fin n) (c : Fin (l ⊓ n)) :
    (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
  have hz (r : Fin n) (c : Fin (l ⊓ n)) :
    z r c =
      (if hr : r.val < l ⊓ n then
        if c.val < l ⊓ n - 1 - r.val then 0
        else Real.exp (A r ⟨c.val - (l ⊓ n - 1 - r.val), by have := c.isLt; have := hL; omega⟩)
      else
        Real.exp (A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩)) / A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum := by
    unfold z
    rw [div_get, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    congr 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : r.val < l ⊓ n then
      rw [dite_eq_left hr, dite_eq_left hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hp : c.val < l ⊓ n - 1 - r.val then
        rw [dite_eq_left (by simpa using hp), ite_eq_left hp]
        simp
      else
        rw [dite_eq_right (by simpa using hp), ite_eq_right hp]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        simp only [Nat.zero_add]
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        simp
        omega
        all_goals try exact (hFpref ⟨r.val, hr⟩).out
    else
      rw [dite_eq_right hr, dite_eq_right hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast, Function.exp, Exp.exp]
      have hs : (⟨((r.val - l ⊓ n : ℕ) : ℤ) + 1, ((r.val - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
          ⟨((r.val - l ⊓ n + 1 : ℕ) : ℤ), ((r.val - l ⊓ n + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [GetSliceFin hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      have hrow : (⟨r.val - l ⊓ n + l ⊓ n, by have := r.isLt; have := hL; omega⟩ : Fin n) = r := by
        apply Fin.ext
        simp
        have := hL
        omega
      have hidx : (r.val - l ⊓ n + l ⊓ n : ℕ) = r.val := by
        have := hL
        omega
      simp only [hidx, GetElem.getElem]
      have hrow' : (⟨r.val, r.isLt⟩ : Fin n) = r := Fin.ext rfl
      rw [hrow']
      apply congrArg Real.exp
      apply congrArg A[r]
      apply Fin.ext
      simp
      have := Nat.le_of_not_gt hr
      omega
      all_goals try exact (hFwin ⟨r.val - l ⊓ n, by have := r.isLt; have := Nat.le_of_not_gt hr; omega⟩).out
  have : NeZero (1 : ℕ) := ⟨by decide⟩
  have h1n : 1 ⊓ n = 1 := Nat.min_eq_left (NeZero.one_le (n := n))
  have hW : l ⊓ n + 1 ⊓ n - 1 = l ⊓ n := by
    have := h1n
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have hstartG (r : Fin n) : r.val + 1 - l = r.val + 1 - l ⊓ n := by
    have := r.isLt
    have := NeZero.pos l
    have := hL
    have := NeZero.pos n
    omega
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (n - 1 ⊓ n + 1 ⊓ n = n) := ⟨Nat.sub_add_cancel inf_le_right⟩
  have : Fact (l ⊓ n - 1 + 1 ⊓ n = l ⊓ n + 1 ⊓ n - 1) := by
    refine ⟨?_⟩
    have := h1n
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have hGpref : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n = i) := by
    intro i
    refine ⟨?_⟩
    simp only [LengthSlice.eq.SubMin]
    have hi := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - 1 - (i : ℕ) + (i : ℕ) = l ⊓ n - 1) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [Nat.sub_add_cancel]
    omega
  have hGleft : ∀ i : Fin (n - l ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n - 1) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := inf_le_right (a := l) (b := n)
    have hs : (⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨(((i : ℕ) + 1 : ℕ) : ℤ), (((i : ℕ) + l ⊓ n : ℕ) : ℤ), 1⟩ := by rfl
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    have hin : (i : ℕ) + l ⊓ n ≤ n := by omega
    simp only [Nat.min_eq_left hin]
    omega
  have hFdiag : ∀ i : Fin (n - 1 ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((1 ⊓ n : ℕ) : ℤ), 1⟩ n = 1 ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hu := inf_le_right (a := (1 : ℕ)) (b := n)
    rw [← Nat.cast_add, LengthSlice.eq.SubMin]
    have hin : (i : ℕ) + 1 ⊓ n ≤ n := by omega
    simp only [Nat.min_eq_left hin]
    omega
  have hFlast : ∀ i : Fin (1 ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((1 ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = 1 ⊓ n - i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hun := inf_le_right (a := (1 : ℕ)) (b := n)
    have hs : (⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((1 ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((i + n - 1 ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
      congr 1
      omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have hFappend : ∀ i : Fin (1 ⊓ n), Fact (1 ⊓ n - (i : ℕ) + (i : ℕ) = 1 ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [Nat.sub_add_cancel]
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
      ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ (l ⊓ n + 1 ⊓ n - 1) = i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
        ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
      ⟨((l ⊓ n - 1 - i : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
      congr 1 <;> omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩
      (l ⊓ n + 1 ⊓ n - 1) = (l ⊓ n - 1)) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    ·
      have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
        omega
      rw [hs]
      simp only [LengthSlice.eq.SubMin]
      omega
  have : Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1,
      ((l ⊓ n : ℕ) : ℤ) + ((1 ⊓ n : ℕ) : ℤ) - 1, 1⟩
      (l ⊓ n + 1 ⊓ n - 1) = 1 ⊓ n) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    ·
      have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
          ((l ⊓ n : ℕ) : ℤ) + ((1 ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + 1 ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1 <;> omega
      rw [hs]
      simp only [LengthSlice.eq.SubMin]
      omega
  have : ∀ i : Fin (1 ⊓ n), Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1,
      ((l ⊓ n : ℕ) : ℤ) + ((1 ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ), 1⟩
      (l ⊓ n + 1 ⊓ n - 1) = (1 ⊓ n - i)) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
        ((l ⊓ n : ℕ) : ℤ) + ((1 ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ), 1⟩ : Slice) =
      ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + 1 ⊓ n - 1 - i : ℕ) : ℤ), 1⟩ := by
      congr 1 <;> omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (i + (n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - l ⊓ n),
      Fact (i + 1 + (l ⊓ n - 1) + (n - i - l ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - 1 ⊓ n),
      Fact (i + 1 ⊓ n + (n - i - 1 ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := (1 : ℕ)) (b := n)
    omega
  have : ∀ i : Fin (1 ⊓ n),
      Fact (i + n - 1 ⊓ n + (1 ⊓ n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := (1 : ℕ)) (b := n)
    omega
  let zG : ℝ ^ [n, l ⊓ n + 1 ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - 1 ⊓ n] (A[i, i:i + 1 ⊓ n].exp : Fin (1 ⊓ n) → ℝ))
        ([i < 1 ⊓ n] ((A[i + n - 1 ⊓ n, i + n - 1 ⊓ n:n].exp : Fin (1 ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (1 ⊓ n) → ℝ)) :
        ℝ ^ [n, 1 ⊓ n]) :
      ℝ ^ [n, l ⊓ n + 1 ⊓ n - 1]) / (([i < n] A[i, (i + 1 - l : ℕ): n ⊓ (i + 1)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  have hcols : l ⊓ n - 1 + 1 ⊓ n = l ⊓ n + 1 ⊓ n - 1 := by
    have := h1n
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have hleft : l ⊓ n + (n - l ⊓ n) = n := Nat.add_sub_of_le inf_le_right
  have hright : n - 1 ⊓ n + 1 ⊓ n = n := Nat.sub_add_cancel inf_le_right
  have hzG (r : Fin n) (c : Fin (l ⊓ n + 1 ⊓ n - 1)) :
    zG r c =
      (if c.val < l ⊓ n - 1 then
        if hr : r.val < l ⊓ n then
          if c.val < l ⊓ n - 1 - r.val then 0
          else Real.exp (A r ⟨c.val - (l ⊓ n - 1 - r.val), by have := c.isLt; have := hL; have := h1n; omega⟩)
        else
          Real.exp (A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; have := h1n; omega⟩)
      else
        Real.exp (A r r)) / A[r, (r + 1 - l : ℕ): n ⊓ (r + 1)].exp.sum := by
    have div_get (M : ℝ ^ [n, l ⊓ n + 1 ⊓ n - 1]) (v : Fin n → ℝ) :
      (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
    unfold zG
    rw [div_get]
    congr 1
    erw [CastCongrArgFun_Pow.eq.ReindexReflFin_FinCongr.Eq hcols]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hc : c.val < l ⊓ n - 1 then
      rw [dite_eq_left (by simpa using hc), ite_eq_left hc]
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hleft]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hr : r.val < l ⊓ n then
        rw [dite_eq_left hr, dite_eq_left hr]
        if hp : c.val < l ⊓ n - 1 - r.val then
          rw [ite_eq_left hp]
          erw [Vector.GetCast.eq.Get.of.Eq.fun]
          simp only [Fin.cast]
          rw [Vector.GetAppend.eq.Ite_Get.fun]
          rw [dite_eq_left (by simpa using hp)]
          simp
          omega
        else
          rw [ite_eq_right hp]
          erw [Vector.GetCast.eq.Get.of.Eq.fun]
          simp only [Fin.cast]
          rw [Vector.GetAppend.eq.Ite_Get.fun]
          rw [dite_eq_right (by simpa using hp)]
          erw [Vector.GetCast.eq.Get.of.Eq.fun]
          simp only [Fin.cast, Function.exp, Exp.exp]
          have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ), 1⟩ : Slice) =
              ⟨((0 : ℕ) : ℤ), ((r.val : ℕ) : ℤ), 1⟩ := by
            congr 1
          rw [GetSliceFin hs]
          rw [Vector.GetGet_Slice.eq.Get_Add.fun]
          simp only [Nat.zero_add]
          have hlen : Slice.length ⟨(0 : ℤ), ((r : ℕ) : ℤ), 1⟩ n = r.val := by
            have hs0 : (⟨(0 : ℤ), ((r : ℕ) : ℤ), 1⟩ : Slice) =
                ⟨((0 : ℕ) : ℤ), ((r.val : ℕ) : ℤ), 1⟩ := by
              congr 1
            rw [hs0, LengthSlice.eq.SubMin]
            have := r.isLt
            omega
          all_goals try exact (hGpref ⟨r.val, hr⟩).out
          all_goals try omega
          simp [GetElem.getElem]
      else
        rw [dite_eq_right hr, dite_eq_right hr]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨((r.val - l ⊓ n : ℕ) : ℤ) + 1, ((r.val - l ⊓ n : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
            ⟨((r.val - l ⊓ n + 1 : ℕ) : ℤ), ((r.val - l ⊓ n + l ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        all_goals try exact (hGleft ⟨r.val - l ⊓ n, by have := r.isLt; have := hL; omega⟩).out
        have hrow : (⟨r.val - l ⊓ n + l ⊓ n, by have := r.isLt; have := hL; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          have := hL
          omega
        have hidx : (r.val - l ⊓ n + l ⊓ n : ℕ) = r.val := by
          have := hL
          omega
        simp only [hidx, GetElem.getElem]
        have hrow' : (⟨r.val, r.isLt⟩ : Fin n) = r := Fin.ext rfl
        rw [hrow']
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        simp
        exact (Nat.sub_add_comm (Nat.le_of_not_gt hr)).symm
    else
      rw [dite_eq_right (by simpa using hc), ite_eq_right hc]
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hright]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hr : r.val < n - 1 ⊓ n then
        rw [dite_eq_left hr]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨((r : ℕ) : ℤ), ((r : ℕ) : ℤ) + ((1 ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((r.val : ℕ) : ℤ), ((r.val + 1 ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        all_goals try exact (hFdiag ⟨r.val, hr⟩).out
        have hc0 : c.val - (l ⊓ n - 1) = 0 := by
          have := c.isLt
          have := h1n
          omega
        have hdiag : (⟨r.val + (c.val - (l ⊓ n - 1)), by have := r.isLt; have := c.isLt; have := h1n; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp [hc0]
        rw [hdiag]
        simp [GetElem.getElem]
      else
        rw [dite_eq_right hr]
        have hrn : r.val = n - 1 := by
          have := r.isLt
          have := h1n
          omega
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        have hc0 : c.val - (l ⊓ n - 1) = 0 := by
          have := c.isLt
          have := h1n
          omega
        rw [dite_eq_left (by omega)]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨((r.val - (n - 1 ⊓ n) : ℕ) : ℤ) + n - (1 ⊓ n : ℕ), (n : ℤ), 1⟩ : Slice) =
            ⟨((r.val : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          omega
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        all_goals try exact (hFlast ⟨r.val - (n - 1 ⊓ n), by have := r.isLt; have := h1n; omega⟩).out
        all_goals try exact (hFappend ⟨r.val - (n - 1 ⊓ n), by have := r.isLt; have := h1n; omega⟩).out
        have hdiag : (⟨r.val + (c.val - (l ⊓ n - 1)), by have := r.isLt; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp [hc0]
        rw [hdiag]
        have hidx : r.val - (n - 1 ⊓ n) + n - 1 ⊓ n = r.val := by
          have := h1n
          omega
        simp only [hidx, GetElem.getElem]
  have hdenG (r : Fin n) :
    A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum =
      A[r, (r + 1 - l : ℕ): n ⊓ (r + 1)].exp.sum := by
    have hs : (r.val + 1 - l ⊓ n : ℕ) = r.val + 1 - l := (hstartG r).symm
    simp only [GetElem.getElem]
    rw [hs]
  have hpackG (r : Fin n) (c : Fin (l ⊓ n)) :
    z r c = zG r ⟨c.val, by have := c.isLt; have := hW; omega⟩ := by
    rw [hz, hzG, hden, hdenG]
    if hr : r.val < l ⊓ n then
      simp only [hr, ↓reduceDIte]
      if hcL : c.val < l ⊓ n - 1 then
        simp only [hcL, ↓reduceIte]
      else
        have hp : ¬ c.val < l ⊓ n - 1 - r.val := by
          have := c.isLt
          omega
        have hcol : c.val - (l ⊓ n - 1 - r.val) = r.val := by
          have := c.isLt
          omega
        simp only [hcL, hp, ↓reduceIte]
        simp [hcol]
    else
      simp only [hr, ↓reduceDIte]
      if hcL : c.val < l ⊓ n - 1 then
        simp only [hcL, ↓reduceIte]
      else
        have hcol : r.val + 1 - l ⊓ n + c.val = r.val := by
          have := c.isLt
          have := Nat.le_of_not_gt hr
          omega
        simp only [hcL, ↓reduceIte]
        simp [hcol]
  have hscat_bound
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1)) :
    l ⊓ n + j.val - i - 1 < l ⊓ n := by
    have := i.isLt
    have := j.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := hL
    simp only [Set.mem_Ioo] at hj
    omega
  have hscat :
    (Matrix.vstack
      ([t < l ⊓ n]
        (((z[t]'(by have := t.isLt; have := hL; omega))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ) ++ (0 : Fin (n - 1 - t) → ℝ) : Fin n → ℝ))
      ([t < n - l ⊓ n]
        ((0 : Fin (t + 1) → ℝ) ++ (z[t + l ⊓ n]'(by have := t.isLt; omega) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - 1 - t - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) i j =
      if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
        z i ⟨l ⊓ n + j.val - i - 1, hscat_bound hj⟩
      else
        0 := by
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hi : i.val < l ⊓ n then
      rw [dite_eq_left hi]
      rw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hjL : j.val < i.val + 1 then
        rw [dite_eq_left (by have := (hFslice ⟨i.val, hi⟩).out; omega)]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        have hs : (⟨((l ⊓ n - i.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((l ⊓ n - i.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ := rfl
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        have hmem : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          have := i.isLt
          have := j.isLt
          have := NeZero.pos l
          have := hL
          omega
        rw [dite_eq_left hmem]
        simp only [GetElem.getElem]
        congr 1
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        omega
        exact (hFslice ⟨i.val, hi⟩).out
      else
        rw [dite_eq_right (by have := (hFslice ⟨i.val, hi⟩).out; omega)]
        have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          omega
        rw [dite_eq_right hmem]
        simp
      all_goals try exact (hFleft ⟨i.val, hi⟩).out
    else
      rw [dite_eq_right hi]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hjL : j.val < i.val + 1 then
        rw [dite_eq_left (by dsimp; have := Nat.le_of_not_gt hi; have := NeZero.pos l; have := hL; omega)]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        simp only [Fin.cast]
        if hj0 : j.val < i.val - l ⊓ n + 1 then
          rw [dite_eq_left (by simpa using hj0)]
          have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
            simp only [Set.mem_Ioo]
            have := i.isLt
            have := NeZero.pos l
            have := hL
            omega
          rw [dite_eq_right hmem]
          simp
        else
          rw [dite_eq_right (by simpa using hj0)]
          have hmem : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
            simp only [Set.mem_Ioo]
            have := i.isLt
            have := j.isLt
            have := NeZero.pos l
            have := hL
            have := Nat.le_of_not_gt hi
            omega
          rw [dite_eq_left hmem]
          have hrow : (⟨i.val - l ⊓ n + l ⊓ n, by have := i.isLt; have := hL; omega⟩ : Fin n) = i := by
            apply Fin.ext
            simp
            have := hL
            have := Nat.le_of_not_gt hi
            omega
          simp only [GetElem.getElem]
          rw [hrow]
          congr 1
          apply Fin.ext
          simp
          have := Nat.le_of_not_gt hi
          have := NeZero.pos l
          have := hL
          omega
      else
        rw [dite_eq_right (by dsimp; have := Nat.le_of_not_gt hi; have := NeZero.pos l; have := hL; omega)]
        have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          have := i.isLt
          have := j.isLt
          have := Nat.le_of_not_gt hi
          omega
        rw [dite_eq_right hmem]
        simp
      all_goals try exact (hFright ⟨i.val - l ⊓ n, by have := i.isLt; have := Nat.le_of_not_gt hi; omega⟩).out
  have hgen := XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append (l := l) (u := 1) A
  refine (hgen i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  have hite := (Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append (l := l) (u := 1) (z := zG)).symm
  erw [congrFun (congrFun hite i) j]
  rw [hscat]
  simp only [Matrix.of_apply, Nat.cast_one]
  split_ifs with hj
  ·
    have hcol : l ⊓ n + j.val - i - 1 < l ⊓ n := by
      have := i.isLt
      have := j.isLt
      have := NeZero.pos l
      have := NeZero.pos n
      have := hL
      simp only [Set.mem_Ioo] at hj
      omega
    have hWcol : l ⊓ n + j.val - i - 1 < l ⊓ n + 1 ⊓ n - 1 := by
      have := hW
      omega
    change zG i ⟨l ⊓ n + j.val - i - 1, hWcol⟩ = z i ⟨l ⊓ n + j.val - i - 1, hcol⟩
    exact (hpackG i ⟨_, hcol⟩).symm
  ·
    rfl

/--
Causal band-masked softmax in TensorFlow block layout. Each query attends to
itself and the previous \(l-1\) keys. The compact block stores those
normalized weights, left-padded on the early rows, and the two stacks scatter
them back onto the lower triangle.
-/
@[path]
private lemma tf
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n - 1 + (n - l ⊓ n + 1) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    have hs : (⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (l ⊓ n - i - 1 + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact ((i : ℕ) + l ⊓ n - 1 < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((i : ℕ) : ℤ), (((i : ℕ) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := NeZero.pos l
    have := NeZero.pos n
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n)) := by
    intro i
    refine ⟨?_⟩
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by
      have hmin : n ⊓ (i + 1) = i + 1 := Nat.min_eq_right (by have := i.isLt; omega)
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
    have hs : (⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstop]
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    have hs : (⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) + 1 + (n - i - 1) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact ((i : ℕ) + l ⊓ n + (n - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  let z : ℝ ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([i < l ⊓ n - 1] ((0 : Fin (l ⊓ n - i - 1) → ℝ) ++ ((A[i]'(Fin.LtVal i))[:i + 1].exp : Fin (i + 1) → ℝ) : Fin (l ⊓ n) → ℝ))
      ([i < n - l ⊓ n + 1] ((A[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i))[i:i + l ⊓ n].exp : Fin (l ⊓ n) → ℝ)) :
      ℝ ^ [n, l ⊓ n]) / (([i < n] A[i, (i + 1 - l ⊓ n : ℕ): n ⊓ (i + 1)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ) ++ (0 : Fin (n - i - 1) → ℝ) : Fin n → ℝ))
      ([i < n - l ⊓ n + 1]
        ((0 : Fin i → ℝ) ++ (z[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) := by
-- proof
  intro hFrows hFn hFpref hFpad hFrow hFwin hFden hFslice hFleft hFright z i j
  have hL : l ⊓ n ≤ n := inf_le_right
  have hrows : l ⊓ n - 1 + (n - l ⊓ n + 1) = n := by
    have := NeZero.pos l
    have := hL
    have := NeZero.pos n
    omega
  have hstart (r : Fin n) : r.val + 1 - l = r.val + 1 - l ⊓ n := by
    have := r.isLt
    have := NeZero.pos l
    have := hL
    have := NeZero.pos n
    omega
  have hz (r : Fin n) (c : Fin (l ⊓ n)) :
    z r c =
      (if hr : r.val < l ⊓ n - 1 then
        if c.val < l ⊓ n - r.val - 1 then 0
        else Real.exp (A r ⟨c.val - (l ⊓ n - r.val - 1), by have := c.isLt; have := hL; omega⟩)
      else
        Real.exp (A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩)) / A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum := by
    have div_get (M : ℝ ^ [n, l ⊓ n]) (v : Fin n → ℝ) :
      (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
    unfold z
    rw [div_get, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    congr 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast, Fin.cast]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun,
          Function.exp, GetElem.getElem]
    all_goals
      (try split_ifs); try omega
    all_goals
      try rw [Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals
      try simp only [Fin.cast, Function.exp, Exp.exp]
    case neg =>
      have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
          ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [GetSliceFin hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [Nat.zero_add]
    case neg.h =>
      have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
          ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [hs, LengthSlice.eq.SubMin]
      omega
    all_goals
      try
        have hs : (⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
            ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        have hrow : (⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          have := NeZero.pos l
          have := hL
          omega
        rw [hrow]
        congr 2
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        omega
    all_goals
      try
        have hs : (⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
            ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [hs, LengthSlice.eq.SubMin]
        have := r.isLt
        have := hL
        omega
  have : NeZero (1 : ℕ) := ⟨by decide⟩
  have h1n : 1 ⊓ n = 1 := Nat.min_eq_left (NeZero.one_le (n := n))
  have hW : l ⊓ n + 1 ⊓ n - 1 = l ⊓ n := by
    have := h1n
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (n - 1 ⊓ n + 1 ⊓ n = n) := ⟨Nat.sub_add_cancel inf_le_right⟩
  have : Fact (l ⊓ n - 1 + 1 ⊓ n = l ⊓ n + 1 ⊓ n - 1) := by
    refine ⟨?_⟩
    have := h1n
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have hGpref : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n = i) := by
    intro i
    refine ⟨?_⟩
    simp only [LengthSlice.eq.SubMin]
    have hi := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - 1 - (i : ℕ) + (i : ℕ) = l ⊓ n - 1) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [Nat.sub_add_cancel]
    omega
  have hGleft : ∀ i : Fin (n - l ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n - 1) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := inf_le_right (a := l) (b := n)
    have hs : (⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨(((i : ℕ) + 1 : ℕ) : ℤ), (((i : ℕ) + l ⊓ n : ℕ) : ℤ), 1⟩ := by rfl
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    have hin : (i : ℕ) + l ⊓ n ≤ n := by omega
    simp only [Nat.min_eq_left hin]
    omega
  have hFdiag : ∀ i : Fin (n - 1 ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((1 ⊓ n : ℕ) : ℤ), 1⟩ n = 1 ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hu := inf_le_right (a := (1 : ℕ)) (b := n)
    rw [← Nat.cast_add, LengthSlice.eq.SubMin]
    have hin : (i : ℕ) + 1 ⊓ n ≤ n := by omega
    simp only [Nat.min_eq_left hin]
    omega
  have hFlast : ∀ i : Fin (1 ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((1 ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = 1 ⊓ n - i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hun := inf_le_right (a := (1 : ℕ)) (b := n)
    have hs : (⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((1 ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((i + n - 1 ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
      congr 1
      omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have hFappend : ∀ i : Fin (1 ⊓ n), Fact (1 ⊓ n - (i : ℕ) + (i : ℕ) = 1 ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [Nat.sub_add_cancel]
    omega
  let zG : ℝ ^ [n, l ⊓ n + 1 ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - 1 ⊓ n] (A[i, i:i + 1 ⊓ n].exp : Fin (1 ⊓ n) → ℝ))
        ([i < 1 ⊓ n] ((A[i + n - 1 ⊓ n, i + n - 1 ⊓ n:n].exp : Fin (1 ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (1 ⊓ n) → ℝ)) :
        ℝ ^ [n, 1 ⊓ n]) :
      ℝ ^ [n, l ⊓ n + 1 ⊓ n - 1]) / (([i < n] A[i, (i + 1 - l : ℕ): n ⊓ (i + 1)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  have hcols : l ⊓ n - 1 + 1 ⊓ n = l ⊓ n + 1 ⊓ n - 1 := by
    have := h1n
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have hleft : l ⊓ n + (n - l ⊓ n) = n := Nat.add_sub_of_le inf_le_right
  have hright : n - 1 ⊓ n + 1 ⊓ n = n := Nat.sub_add_cancel inf_le_right
  have hzG (r : Fin n) (c : Fin (l ⊓ n + 1 ⊓ n - 1)) :
    zG r c =
      (if c.val < l ⊓ n - 1 then
        if hr : r.val < l ⊓ n then
          if c.val < l ⊓ n - 1 - r.val then 0
          else Real.exp (A r ⟨c.val - (l ⊓ n - 1 - r.val), by have := c.isLt; have := hL; have := h1n; omega⟩)
        else
          Real.exp (A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; have := h1n; omega⟩)
      else
        Real.exp (A r r)) / A[r, (r + 1 - l : ℕ): n ⊓ (r + 1)].exp.sum := by
    have div_get (M : ℝ ^ [n, l ⊓ n + 1 ⊓ n - 1]) (v : Fin n → ℝ) :
      (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
    unfold zG
    rw [div_get]
    congr 1
    erw [CastCongrArgFun_Pow.eq.ReindexReflFin_FinCongr.Eq hcols]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hc : c.val < l ⊓ n - 1 then
      rw [dite_eq_left (by simpa using hc), ite_eq_left hc]
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hleft]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hr : r.val < l ⊓ n then
        rw [dite_eq_left hr, dite_eq_left hr]
        if hp : c.val < l ⊓ n - 1 - r.val then
          rw [ite_eq_left hp]
          erw [Vector.GetCast.eq.Get.of.Eq.fun]
          simp only [Fin.cast]
          rw [Vector.GetAppend.eq.Ite_Get.fun]
          rw [dite_eq_left (by simpa using hp)]
          simp
          omega
        else
          rw [ite_eq_right hp]
          erw [Vector.GetCast.eq.Get.of.Eq.fun]
          simp only [Fin.cast]
          rw [Vector.GetAppend.eq.Ite_Get.fun]
          rw [dite_eq_right (by simpa using hp)]
          erw [Vector.GetCast.eq.Get.of.Eq.fun]
          simp only [Fin.cast, Function.exp, Exp.exp]
          have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ), 1⟩ : Slice) =
              ⟨((0 : ℕ) : ℤ), ((r.val : ℕ) : ℤ), 1⟩ := by
            congr 1
          rw [GetSliceFin hs]
          rw [Vector.GetGet_Slice.eq.Get_Add.fun]
          simp only [Nat.zero_add]
          have hlen : Slice.length ⟨(0 : ℤ), ((r : ℕ) : ℤ), 1⟩ n = r.val := by
            have hs0 : (⟨(0 : ℤ), ((r : ℕ) : ℤ), 1⟩ : Slice) =
                ⟨((0 : ℕ) : ℤ), ((r.val : ℕ) : ℤ), 1⟩ := by
              congr 1
            rw [hs0, LengthSlice.eq.SubMin]
            have := r.isLt
            omega
          all_goals try exact (hGpref ⟨r.val, hr⟩).out
          all_goals try omega
          simp [GetElem.getElem]
      else
        rw [dite_eq_right hr, dite_eq_right hr]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨((r.val - l ⊓ n : ℕ) : ℤ) + 1, ((r.val - l ⊓ n : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
            ⟨((r.val - l ⊓ n + 1 : ℕ) : ℤ), ((r.val - l ⊓ n + l ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        all_goals try exact (hGleft ⟨r.val - l ⊓ n, by have := r.isLt; have := hL; omega⟩).out
        have hrow : (⟨r.val - l ⊓ n + l ⊓ n, by have := r.isLt; have := hL; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          have := hL
          omega
        have hidx : (r.val - l ⊓ n + l ⊓ n : ℕ) = r.val := by
          have := hL
          omega
        simp only [hidx, GetElem.getElem]
        have hrow' : (⟨r.val, r.isLt⟩ : Fin n) = r := Fin.ext rfl
        rw [hrow']
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        simp
        exact (Nat.sub_add_comm (Nat.le_of_not_gt hr)).symm
    else
      rw [dite_eq_right (by simpa using hc), ite_eq_right hc]
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hright]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hr : r.val < n - 1 ⊓ n then
        rw [dite_eq_left hr]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨((r : ℕ) : ℤ), ((r : ℕ) : ℤ) + ((1 ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((r.val : ℕ) : ℤ), ((r.val + 1 ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        all_goals try exact (hFdiag ⟨r.val, hr⟩).out
        have hc0 : c.val - (l ⊓ n - 1) = 0 := by
          have := c.isLt
          have := h1n
          omega
        have hdiag : (⟨r.val + (c.val - (l ⊓ n - 1)), by have := r.isLt; have := c.isLt; have := h1n; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp [hc0]
        rw [hdiag]
        simp [GetElem.getElem]
      else
        rw [dite_eq_right hr]
        have hrn : r.val = n - 1 := by
          have := r.isLt
          have := h1n
          omega
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        have hc0 : c.val - (l ⊓ n - 1) = 0 := by
          have := c.isLt
          have := h1n
          omega
        rw [dite_eq_left (by omega)]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨((r.val - (n - 1 ⊓ n) : ℕ) : ℤ) + n - (1 ⊓ n : ℕ), (n : ℤ), 1⟩ : Slice) =
            ⟨((r.val : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
          congr 1
          omega
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        all_goals try exact (hFlast ⟨r.val - (n - 1 ⊓ n), by have := r.isLt; have := h1n; omega⟩).out
        all_goals try exact (hFappend ⟨r.val - (n - 1 ⊓ n), by have := r.isLt; have := h1n; omega⟩).out
        have hdiag : (⟨r.val + (c.val - (l ⊓ n - 1)), by have := r.isLt; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp [hc0]
        rw [hdiag]
        have hidx : r.val - (n - 1 ⊓ n) + n - 1 ⊓ n = r.val := by
          have := h1n
          omega
        simp only [hidx, GetElem.getElem]
  have hden (r : Fin n) :
    A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum =
      A[r, (r + 1 - l : ℕ): n ⊓ (r + 1)].exp.sum := by
    have hs : (r.val + 1 - l ⊓ n : ℕ) = r.val + 1 - l := (hstart r).symm
    simp only [GetElem.getElem]
    rw [hs]
  have hpack (r : Fin n) (c : Fin (l ⊓ n)) :
    z r c = zG r ⟨c.val, by have := c.isLt; have := hW; omega⟩ := by
    rw [hz, hzG, hden]
    if hr : r.val < l ⊓ n - 1 then
      have hrL : r.val < l ⊓ n := by
        have := NeZero.pos l
        have := NeZero.pos n
        omega
      simp only [hr, hrL, ↓reduceDIte]
      if hp : c.val < l ⊓ n - r.val - 1 then
        have hpG : c.val < l ⊓ n - 1 - r.val := by omega
        have hcL : c.val < l ⊓ n - 1 := by
          have := c.isLt
          omega
        simp only [hp, hpG, hcL, ↓reduceIte]
      else
        have hpG : ¬ c.val < l ⊓ n - 1 - r.val := by omega
        if hcL : c.val < l ⊓ n - 1 then
          simp only [hp, hpG, hcL, ↓reduceIte]
          apply congrArg (fun x => x / _)
          apply congrArg Real.exp
          apply congrArg A[r]
          apply Fin.ext
          simp
          omega
        else
          have hcEq : c.val = l ⊓ n - 1 := by
            have := c.isLt
            omega
          simp only [hp, hcL, ↓reduceIte]
          have hcol : c.val - (l ⊓ n - r.val - 1) = r.val := by omega
          simp [hcol]
    else
      have hrn : ¬ r.val < l ⊓ n - 1 := hr
      simp only [hrn, ↓reduceDIte]
      if hrL : r.val < l ⊓ n then
        have hrEq : r.val = l ⊓ n - 1 := by omega
        if hcL : c.val < l ⊓ n - 1 then
          simp only [hrL, hcL, ↓reduceDIte, ↓reduceIte]
          have hpG : ¬ c.val < l ⊓ n - 1 - r.val := by omega
          simp only [hpG, ↓reduceIte]
          apply congrArg (fun x => x / _)
          apply congrArg Real.exp
          apply congrArg A[r]
          apply Fin.ext
          simp
          have : r.val + 1 - l ⊓ n = 0 := by omega
          have hpad : l ⊓ n - 1 - r.val = 0 := by omega
          simp [this, hpad]
        else
          rw [dite_eq_left hrL, ite_eq_right hcL]
          have hcol : r.val + 1 - l ⊓ n + c.val = r.val := by
            have := c.isLt
            omega
          simp [hcol]
      else
        if hcL : c.val < l ⊓ n - 1 then
          rw [dite_eq_right hrL, ite_eq_left hcL]
        else
          rw [dite_eq_right hrL, ite_eq_right hcL]
          have hcol : r.val + 1 - l ⊓ n + c.val = r.val := by
            have := c.isLt
            have := h1n
            omega
          simp [hcol]
  have hscat_bound
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1)) :
    l ⊓ n + j.val - i - 1 < l ⊓ n := by
    have := i.isLt
    have := j.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := inf_le_right (a := l) (b := n)
    simp only [Set.mem_Ioo] at hj
    omega
  have hscat :
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ) ++ (0 : Fin (n - i - 1) → ℝ) : Fin n → ℝ))
      ([i < n - l ⊓ n + 1]
        ((0 : Fin i → ℝ) ++ (z[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) i j =
      if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
        z i ⟨l ⊓ n + j.val - i - 1, hscat_bound hj⟩
      else
        0 := by
    have hL : l ⊓ n ≤ n := inf_le_right
    have hrows : l ⊓ n - 1 + (n - l ⊓ n + 1) = n := by
      have := NeZero.pos l
      have := hL
      have := NeZero.pos n
      omega
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> try omega
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast, Fin.cast]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try omega
    all_goals try intros
    all_goals
      try
        exfalso
        simp only [Set.mem_Ioo] at *
        omega
    all_goals
      try rw [Vector.GetGet_Slice.eq.Get_Add.fun]
    all_goals
      try
        congr 1
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        have := i.isLt
        have := j.isLt
        have := NeZero.pos n
        omega
    all_goals
      try
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        have := i.isLt
        have := j.isLt
        have := NeZero.pos n
        omega
  have hgen := XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf (l := l) (u := 1) A
  refine (hgen i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  have hite := (Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := 1) (z := zG)).symm
  erw [congrFun (congrFun hite i) j]
  rw [hscat]
  simp only [Matrix.of_apply, Nat.cast_one]
  split_ifs with hj
  ·
    have hcol : l ⊓ n + j.val - i - 1 < l ⊓ n := by
      have := i.isLt
      have := j.isLt
      have := NeZero.pos l
      have := NeZero.pos n
      have := hL
      simp only [Set.mem_Ioo] at hj
      omega
    have hWcol : l ⊓ n + j.val - i - 1 < l ⊓ n + 1 ⊓ n - 1 := by
      have := hW
      omega
    change zG i ⟨l ⊓ n + j.val - i - 1, hWcol⟩ = z i ⟨l ⊓ n + j.val - i - 1, hcol⟩
    exact (hpack i ⟨_, hcol⟩).symm
  ·
    rfl

/--
Causal band-masked softmax in PyTorch block layout, stored in log-sum-exp form.
Each query attends to itself and the previous \(l-1\) keys. Unused prefix pads
are \(-\infty\), which exponentiate to \(0\). The two stacks scatter \(\exp(z)\)
back onto the lower triangle. This is the log-domain form of the
[Matrix PyTorch reassembly](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.main).
-/
@[path]
private lemma lower_triangle
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) < n) := fun i => ⟨Nat.lt_of_lt_of_le i.isLt inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    have hs : (⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - 1 - (i : ℕ) + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + l ⊓ n < n) := fun i => ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨(((i : ℕ) + 1 : ℕ) : ℤ), (((i : ℕ) + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨(i + 1 - l : ℕ), ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n)) := by
    intro i
    refine ⟨?_⟩
    have hstart : ((i + 1 - l : ℕ) : ℤ) = ((i.val + 1 - l ⊓ n : ℕ) : ℤ) := by
      have := i.isLt
      have := inf_le_right (a := l) (b := n)
      have := NeZero.pos l
      have := NeZero.pos n
      omega
    have hs : (⟨(i + 1 - l : ℕ), ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i.val + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstart]
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) + 1 + (n - 1 - i) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + 1 + l ⊓ n + (n - 1 - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos l; have := NeZero.pos n; omega⟩
  let z : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ (((A : ℝ* ^ [n, n])[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:i + 1] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n - l ⊓ n] (((A : ℝ* ^ [n, n])[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) - ([i < n] ((1 : Fin (l ⊓ n) → ℝ*) * (A[i, (i + 1 - l : ℕ):(i : ℤ) + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - 1 - i) → ℝ*) : Fin n → ℝ*))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ*) ++ (z[i + l ⊓ n]'(by have := i.isLt; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - 1 - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) := by
-- proof
  intro hFrows hFn hFpref hFpad hFrow hFwin hFden hFslice hFleft hFright zS
  let z : ℝ ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ ((A[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:i + 1] : Fin (i + 1) → ℝ) : Fin (l ⊓ n) → ℝ))
      ([i < n - l ⊓ n] ((A[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → ℝ)) :
      ℝ ^ [n, l ⊓ n]) - (([i < n] A[i, (i + 1 - l : ℕ):(i : ℤ) + 1].exp.sum.log : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  have hL : l ⊓ n ≤ n := inf_le_right
  have hrows : l ⊓ n + (n - l ⊓ n) = n := Nat.add_sub_of_le inf_le_right
  have hstart (r : Fin n) : ((r + 1 - l : ℕ) : ℤ) = ((r.val + 1 - l ⊓ n : ℕ) : ℤ) := by
    have := r.isLt
    have := NeZero.pos l
    have := hL
    have := NeZero.pos n
    omega
  have hstop (r : Fin n) : (n : ℤ) ⊓ ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by
    have hmin : n ⊓ (r + 1) = r + 1 := Nat.min_eq_right (by have := r.isLt; omega)
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
  have hden (r : Fin n) :
    A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum =
      A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum := by
    have hs : (⟨(r + 1 - l : ℕ), (r : ℤ) + 1, 1⟩ : Slice) =
        ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ := by
      rw [hstart, hstop]
      congr 1
    simp only [GetElem.getElem]
    rw [hs]
  have sub_get (M : ℝ ^ [n, l ⊓ n]) (v : Fin n → Fin 1 → ℝ) (r : Fin n) (c : Fin (l ⊓ n)) :
    (M - v) r c = M r c - v r 0 := rfl
  have htr (v : Fin n → ℝ) (r : Fin n) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
  have hz (r : Fin n) (c : Fin (l ⊓ n)) :
    z r c =
      (if hr : r.val < l ⊓ n then
        if c.val < l ⊓ n - 1 - r.val then 0
        else A r ⟨c.val - (l ⊓ n - 1 - r.val), by have := c.isLt; have := hL; omega⟩
      else
        A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩) - A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log := by
    unfold z
    rw [sub_get, htr, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    congr 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : r.val < l ⊓ n then
      rw [dite_eq_left hr, dite_eq_left hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hp : c.val < l ⊓ n - 1 - r.val then
        rw [dite_eq_left (by simpa using hp), ite_eq_left hp]
        simp
      else
        rw [dite_eq_right (by simpa using hp), ite_eq_right hp]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        simp only [Nat.zero_add]
        apply congrArg A[r]
        apply Fin.ext
        simp
        omega
        all_goals try exact (hFpref ⟨r.val, hr⟩).out
    else
      rw [dite_eq_right hr, dite_eq_right hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      have hs : (⟨((r.val - l ⊓ n : ℕ) : ℤ) + 1, ((r.val - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
          ⟨((r.val - l ⊓ n + 1 : ℕ) : ℤ), ((r.val - l ⊓ n + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [GetSliceFin hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      have hidx : (r.val - l ⊓ n + l ⊓ n : ℕ) = r.val := by
        have := hL
        omega
      simp only [hidx, GetElem.getElem]
      have hrow' : (⟨r.val, r.isLt⟩ : Fin n) = r := Fin.ext rfl
      rw [hrow']
      apply congrArg A[r]
      apply Fin.ext
      simp
      have := Nat.le_of_not_gt hr
      omega
      all_goals try exact (hFwin ⟨r.val - l ⊓ n, by have := r.isLt; have := Nat.le_of_not_gt hr; omega⟩).out
  have hzS (r : Fin n) (c : Fin (l ⊓ n)) :
    zS r c =
      (if hr : r.val < l ⊓ n then
        if c.val < l ⊓ n - 1 - r.val then (-∞ : ℝ*)
        else ↑(A r ⟨c.val - (l ⊓ n - 1 - r.val), by have := c.isLt; have := hL; omega⟩)
      else
        ↑(A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩)) - (A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*) := by
    unfold zS
    rw [Matrix.sub_apply, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    congr 1
    ·
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hr : r.val < l ⊓ n then
        have : Fact (l ⊓ n - 1 - r.val + (r.val + 1) = l ⊓ n) := hFpad ⟨r.val, hr⟩
        rw [dite_eq_left hr, dite_eq_left hr]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        if hp : c.val < l ⊓ n - 1 - r.val then
          rw [dite_eq_left (by simpa using hp), ite_eq_left hp]
          all_goals try exact (hFpref ⟨r.val, hr⟩).out
          exact mul_one (-∞ : ℝ*)
        else
          rw [dite_eq_right (by simpa using hp), ite_eq_right hp]
          erw [Vector.GetCast.eq.Get.of.Eq.fun]
          simp only [Fin.cast]
          have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
              ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
            congr 1
          rw [GetSliceFin hs]
          erw [Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := r.val + 1)]
          simp only [Nat.zero_add]
          all_goals try exact (hFpref ⟨r.val, hr⟩).out
          rfl
        all_goals try exact (hFpad ⟨r.val, hr⟩).out
      else
        rw [dite_eq_right hr, dite_eq_right hr]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        have hs : (⟨((r.val - l ⊓ n : ℕ) : ℤ) + 1, ((r.val - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
            ⟨((r.val - l ⊓ n + 1 : ℕ) : ℤ), ((r.val - l ⊓ n + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        have hidx : (r.val - l ⊓ n + l ⊓ n : ℕ) = r.val := by
          have := hL
          omega
        simp only [hidx, GetElem.getElem]
        have hrow' : (⟨r.val, r.isLt⟩ : Fin n) = r := Fin.ext rfl
        rw [hrow']
        apply congrArg (fun k => ((A : ℝ* ^ [n, n])[r] k))
        apply Fin.ext
        simp
        have := Nat.le_of_not_gt hr
        all_goals try exact (hFwin ⟨r.val - l ⊓ n, by have := r.isLt; have := Nat.le_of_not_gt hr; omega⟩).out
        omega
    ·
      change ((1 : Fin (l ⊓ n) → ℝ*) * (A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*)) c =
        (A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*)
      exact one_mul _
  let zD : ℝ ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ ((A[i]'(by have := i.isLt; have := hL; omega))[:i + 1].exp : Fin (i + 1) → ℝ) : Fin (l ⊓ n) → ℝ))
      ([i < n - l ⊓ n] ((A[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1].exp : Fin (l ⊓ n) → ℝ)) :
      ℝ ^ [n, l ⊓ n]) / (([i < n] A[i, (i + 1 - l : ℕ):(i : ℤ) + 1].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  have div_get (M : ℝ ^ [n, l ⊓ n]) (v : Fin n → ℝ) (r : Fin n) (c : Fin (l ⊓ n)) :
    (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
  have hzD (r : Fin n) (c : Fin (l ⊓ n)) :
    zD r c =
      (if hr : r.val < l ⊓ n then
        if c.val < l ⊓ n - 1 - r.val then 0
        else Real.exp (A r ⟨c.val - (l ⊓ n - 1 - r.val), by have := c.isLt; have := hL; omega⟩)
      else
        Real.exp (A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩)) / A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum := by
    unfold zD
    rw [div_get, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    congr 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : r.val < l ⊓ n then
      rw [dite_eq_left hr, dite_eq_left hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hp : c.val < l ⊓ n - 1 - r.val then
        rw [dite_eq_left (by simpa using hp), ite_eq_left hp]
        simp
      else
        rw [dite_eq_right (by simpa using hp), ite_eq_right hp]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        simp only [Nat.zero_add]
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        simp
        omega
        all_goals try exact (hFpref ⟨r.val, hr⟩).out
    else
      rw [dite_eq_right hr, dite_eq_right hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast, Function.exp, Exp.exp]
      have hs : (⟨((r.val - l ⊓ n : ℕ) : ℤ) + 1, ((r.val - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
          ⟨((r.val - l ⊓ n + 1 : ℕ) : ℤ), ((r.val - l ⊓ n + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [GetSliceFin hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      have hidx : (r.val - l ⊓ n + l ⊓ n : ℕ) = r.val := by
        have := hL
        omega
      simp only [hidx, GetElem.getElem]
      have hrow' : (⟨r.val, r.isLt⟩ : Fin n) = r := Fin.ext rfl
      rw [hrow']
      apply congrArg Real.exp
      apply congrArg A[r]
      apply Fin.ext
      simp
      have := Nat.le_of_not_gt hr
      omega
      all_goals try exact (hFwin ⟨r.val - l ⊓ n, by have := r.isLt; have := Nat.le_of_not_gt hr; omega⟩).out
  have hpos (r : Fin n) : 0 < A[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum := by
    rw [hden r]
    have h := Matrix.Lt0SumExpGet (l := l) (u := 1) A r
    have hstartNat (r : Fin n) : r.val + 1 - l = r.val + 1 - l ⊓ n := by
      have := r.isLt
      have := NeZero.pos l
      have := hL
      have := NeZero.pos n
      omega
    have hs : (⟨((r.val + 1 - l : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ : Slice) =
        ⟨((r.val + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ := by
      rw [hstartNat r]
    change 0 < Function.sum (Function.exp (A[r].getSliceFin ⟨((r.val + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩))
    rwa [← hs]
  have hvalid (r : Fin n) (c : Fin (l ⊓ n))
    (hc : l ⊓ n ≤ r.val ∨ l ⊓ n - 1 - r.val ≤ c.val) :
    Real.exp (z r c) = zD r c := by
    rw [hz, hzD]
    have hp := hpos r
    rw [Real.exp_sub, Real.exp_log hp]
    split_ifs
    ·
      obtain hr' | hc' := hc
      · omega
      · omega
    · rfl
    · rfl
  have hvalidS (r : Fin n) (c : Fin (l ⊓ n))
    (hc : l ⊓ n ≤ r.val ∨ l ⊓ n - 1 - r.val ≤ c.val) :
    (zS r c).exp = ((z r c).exp : ℝ*) := by
    rw [hzS, hz]
    have hcoe (x : ℝ) : Hyperreal.exp (x : ℝ*) = (Real.exp x : ℝ*) := rfl
    split_ifs
    ·
      obtain hr' | hc' := hc
      · omega
      · omega
    ·
      rw [← Hyperreal.coe_sub, hcoe]
    ·
      rw [← Hyperreal.coe_sub, hcoe]
  have hscatEq :
    (Matrix.vstack
      ([i < l ⊓ n]
        (((zS[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - 1 - i) → ℝ*) : Fin n → ℝ*))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ*) ++ (zS[i + l ⊓ n]'(by have := i.isLt; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - 1 - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) =
    ↑(Matrix.vstack
      ([i < l ⊓ n]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ).exp ++ (0 : Fin (n - 1 - i) → ℝ) : Fin n → ℝ))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ) ++ (z[i + l ⊓ n]'(by have := i.isLt; omega) : Fin (l ⊓ n) → ℝ).exp ++ (0 : Fin (n - 1 - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) := by
    ext i j
    have hcoeM (M : ℝ ^ [n, n]) : (↑M : ℝ* ^ [n, n]) i j = (M i j : ℝ*) := rfl
    rw [hcoeM]
    have hscat_bound
      (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1)) :
      l ⊓ n + j.val - i - 1 < l ⊓ n := by
      have := i.isLt
      have := j.isLt
      have := NeZero.pos l
      have := NeZero.pos n
      have := hL
      simp only [Set.mem_Ioo] at hj
      omega
    have hscatS :
      (Matrix.vstack
        ([t < l ⊓ n]
          (((zS[t]'(by have := t.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ*).exp ++ (0 : Fin (n - 1 - t) → ℝ*) : Fin n → ℝ*))
        ([t < n - l ⊓ n]
          ((0 : Fin (t + 1) → ℝ*) ++ (zS[t + l ⊓ n]'(by have := t.isLt; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - 1 - t - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
        ℝ* ^ [n, n]) i j =
        if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
          (zS i ⟨l ⊓ n + j.val - i - 1, hscat_bound hj⟩).exp
        else
          0 := by
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hi : i.val < l ⊓ n then
        have : Fact ((i : ℕ) + 1 + (n - 1 - i) = n) := hFleft ⟨i.val, hi⟩
        rw [dite_eq_left hi]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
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
          have hrow : (⟨i.val, (hFn ⟨i.val, hi⟩).out⟩ : Fin n) = i := Fin.ext rfl
          simp only [GetElem.getElem]
          rw [hrow]
          apply congrArg Hyperreal.exp
          apply congrArg (zS i)
          apply Fin.ext
          simp
          have := NeZero.pos l
          have := hL
          omega
        else
          rw [dite_eq_right (by have := (hFslice ⟨i.val, hi⟩).out; omega)]
          have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
            simp only [Set.mem_Ioo]
            omega
          rw [dite_eq_right hmem]
          simp
        all_goals try exact (hFleft ⟨i.val, hi⟩).out
      else
        have hi' : i.val - l ⊓ n < n - l ⊓ n := by
          have := i.isLt
          have := hL
          have := Nat.le_of_not_gt hi
          omega
        have : Fact (i.val - l ⊓ n + 1 + l ⊓ n + (n - 1 - (i.val - l ⊓ n) - l ⊓ n) = n) :=
          hFright ⟨i.val - l ⊓ n, hi'⟩
        rw [dite_eq_right hi]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        if hjR : j.val < i.val + 1 then
          have hjR' : j.val < i.val - l ⊓ n + 1 + l ⊓ n := by
            have := Nat.le_of_not_gt hi
            omega
          rw [dite_eq_left hjR']
          rw [Vector.GetAppend.eq.Ite_Get.fun]
          simp only [Fin.cast]
          if hjL : j.val < i.val - l ⊓ n + 1 then
            rw [dite_eq_left hjL]
            have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
              simp only [Set.mem_Ioo]
              have := Nat.le_of_not_gt hi
              have := NeZero.pos l
              have := hL
              omega
            rw [dite_eq_right hmem]
            simp
          else
            rw [dite_eq_right hjL]
            simp only [Function.exp, Exp.exp]
            have hmem : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
              simp only [Set.mem_Ioo]
              have := i.isLt
              have := j.isLt
              have := NeZero.pos l
              have := hL
              have := Nat.le_of_not_gt hi
              have := Nat.le_of_not_gt hjL
              omega
            rw [dite_eq_left hmem]
            have hrow : (⟨i.val - l ⊓ n + l ⊓ n, by have := i.isLt; have := hL; omega⟩ : Fin n) = i := by
              apply Fin.ext
              simp
              have := Nat.le_of_not_gt hi
              omega
            simp only [GetElem.getElem]
            rw [hrow]
            apply congrArg Hyperreal.exp
            apply congrArg (zS i)
            apply Fin.ext
            simp
            have := Nat.le_of_not_gt hjL
            have := NeZero.pos l
            have := hL
            all_goals try exact (hFright ⟨i.val - l ⊓ n, hi'⟩).out
            omega
        else
          have hjR' : ¬ j.val < i.val - l ⊓ n + 1 + l ⊓ n := by
            have := Nat.le_of_not_gt hjR
            have := Nat.le_of_not_gt hi
            omega
          rw [dite_eq_right hjR']
          have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
            simp only [Set.mem_Ioo]
            omega
          rw [dite_eq_right hmem]
          simp
    have hscatR :
      (Matrix.vstack
        ([t < l ⊓ n]
          (((z[t]'(by have := t.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ).exp ++ (0 : Fin (n - 1 - t) → ℝ) : Fin n → ℝ))
        ([t < n - l ⊓ n]
          ((0 : Fin (t + 1) → ℝ) ++ (z[t + l ⊓ n]'(by have := t.isLt; omega) : Fin (l ⊓ n) → ℝ).exp ++ (0 : Fin (n - 1 - t - l ⊓ n) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) i j =
        if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
          (z i ⟨l ⊓ n + j.val - i - 1, hscat_bound hj⟩).exp
        else
          0 := by
      rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      if hi : i.val < l ⊓ n then
        have : Fact ((i : ℕ) + 1 + (n - 1 - i) = n) := hFleft ⟨i.val, hi⟩
        rw [dite_eq_left hi]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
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
          have hrow : (⟨i.val, (hFn ⟨i.val, hi⟩).out⟩ : Fin n) = i := Fin.ext rfl
          simp only [GetElem.getElem]
          rw [hrow]
          apply congrArg Real.exp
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
            omega
          rw [dite_eq_right hmem]
          simp
        all_goals try exact (hFleft ⟨i.val, hi⟩).out
      else
        have hi' : i.val - l ⊓ n < n - l ⊓ n := by
          have := i.isLt
          have := hL
          have := Nat.le_of_not_gt hi
          omega
        have : Fact (i.val - l ⊓ n + 1 + l ⊓ n + (n - 1 - (i.val - l ⊓ n) - l ⊓ n) = n) :=
          hFright ⟨i.val - l ⊓ n, hi'⟩
        rw [dite_eq_right hi]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        if hjR : j.val < i.val + 1 then
          have hjR' : j.val < i.val - l ⊓ n + 1 + l ⊓ n := by
            have := Nat.le_of_not_gt hi
            omega
          rw [dite_eq_left hjR']
          rw [Vector.GetAppend.eq.Ite_Get.fun]
          simp only [Fin.cast]
          if hjL : j.val < i.val - l ⊓ n + 1 then
            rw [dite_eq_left hjL]
            have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
              simp only [Set.mem_Ioo]
              have := Nat.le_of_not_gt hi
              have := NeZero.pos l
              have := hL
              omega
            rw [dite_eq_right hmem]
            simp
          else
            rw [dite_eq_right hjL]
            simp only [Function.exp, Exp.exp]
            have hmem : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
              simp only [Set.mem_Ioo]
              have := i.isLt
              have := j.isLt
              have := NeZero.pos l
              have := hL
              have := Nat.le_of_not_gt hi
              have := Nat.le_of_not_gt hjL
              omega
            rw [dite_eq_left hmem]
            have hrow : (⟨i.val - l ⊓ n + l ⊓ n, by have := i.isLt; have := hL; omega⟩ : Fin n) = i := by
              apply Fin.ext
              simp
              have := Nat.le_of_not_gt hi
              omega
            simp only [GetElem.getElem]
            rw [hrow]
            apply congrArg Real.exp
            apply congrArg (z i)
            apply Fin.ext
            simp
            have := Nat.le_of_not_gt hjL
            have := NeZero.pos l
            have := hL
            all_goals try exact (hFright ⟨i.val - l ⊓ n, hi'⟩).out
            omega
        else
          have hjR' : ¬ j.val < i.val - l ⊓ n + 1 + l ⊓ n := by
            have := Nat.le_of_not_gt hjR
            have := Nat.le_of_not_gt hi
            omega
          rw [dite_eq_right hjR']
          have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
            simp only [Set.mem_Ioo]
            omega
          rw [dite_eq_right hmem]
          simp
    rw [hscatS, hscatR]
    split_ifs with hj
    ·
      apply hvalidS i ⟨_, hscat_bound hj⟩
      change l ⊓ n ≤ i.val ∨ l ⊓ n - 1 - i.val ≤ l ⊓ n + j.val - i.val - 1
      simp only [Set.mem_Ioo] at hj
      have := i.isLt
      have := j.isLt
      have := NeZero.pos l
      have := hL
      have := inf_le_left (a := l) (b := n)
      omega
    ·
      simp
  rw [hscatEq]
  convert main (l := l) (n := n) A
  ·
    next x =>
    funext c
    have hx : (x : ℕ) < l ⊓ n := x.isLt
    have hr : (x : ℕ) < n := Nat.lt_of_lt_of_le hx hL
    let r : Fin n := ⟨x.val, hr⟩
    have hlen : Slice.length ⟨((l ⊓ n - x.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = x.val + 1 :=
      (hFslice x).out
    have hcol : l ⊓ n - x.val - 1 + c.val < l ⊓ n := by
      have := c.isLt
      have := hx
      have := NeZero.pos l
      have := NeZero.pos n
      omega
    let col : Fin (l ⊓ n) := ⟨l ⊓ n - x.val - 1 + c.val, hcol⟩
    have hc' : c.val < Slice.length ⟨((l ⊓ n - x.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) :=
      hlen.symm ▸ c.isLt
    let c' : Fin (Slice.length ⟨((l ⊓ n - x.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n)) :=
      ⟨c.val, hc'⟩
    have hzx : z[x] = z r := by
      simp only [GetElem.getElem]
      rfl
    have hzDx : zD[x] = zD r := by
      simp only [GetElem.getElem]
      rfl
    have hslice : z[x].getSliceFin ⟨((l ⊓ n - x.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ c' = z r col := by
      rw [hzx, Vector.GetGet_Slice.eq.Get_Add.fun]
    have hsliceD : zD[x].getSliceFin ⟨((l ⊓ n - x.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ c' = zD r col := by
      rw [hzDx, Vector.GetGet_Slice.eq.Get_Add.fun]
    have hvalidc : l ⊓ n ≤ r.val ∨ l ⊓ n - 1 - r.val ≤ col.val :=
      Or.inr (by dsimp [r, col]; omega)
    simp only [Function.exp, Exp.exp]
    erw [Vector.GetCast.eq.Get.of.Eq.fun (h := hlen)]
    erw [Vector.GetCast.eq.Get.of.Eq.fun (h := hlen)]
    simp only [Fin.cast]
    change Real.exp (z[x].getSliceFin ⟨((l ⊓ n - x.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ c') =
      zD[x].getSliceFin ⟨((l ⊓ n - x.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ c'
    rw [hslice, hvalid r col hvalidc, ← hsliceD]
  ·
    next x =>
    funext c
    have hx : (x : ℕ) < n - l ⊓ n := x.isLt
    have hr : x.val + l ⊓ n < n := by have := hL; omega
    let r : Fin n := ⟨x.val + l ⊓ n, hr⟩
    have hget : z[↑x + l ⊓ n] c = z r c := by
      simp only [GetElem.getElem]
      congr 1
    have hgetD : zD[↑x + l ⊓ n] c = zD r c := by
      simp only [GetElem.getElem]
      congr 1
    have hrval : (r : ℕ) = x.val + l ⊓ n := rfl
    have hrle : l ⊓ n ≤ r.val := by
      rw [hrval]
      omega
    have hvalidc : l ⊓ n ≤ r.val ∨ l ⊓ n - 1 - r.val ≤ c.val :=
      Or.inl hrle
    simp only [Function.exp, Exp.exp]
    change Real.exp (z[↑x + l ⊓ n] c) = zD[↑x + l ⊓ n] c
    rw [hget, hvalid r c hvalidc, ← hgetD]

/--
Causal band-masked softmax in TensorFlow block layout, stored in log-sum-exp form.
Each query attends to itself and the previous \(l-1\) keys. Unused prefix pads
are \(-\infty\), which exponentiate to \(0\). The two stacks scatter \(\exp(z)\)
back onto the lower triangle. This is the log-domain form of the
[Matrix TensorFlow reassembly](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.tf).
-/
@[path]
private lemma lower_triangle_tf
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n - 1 + (n + 1 - l ⊓ n) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i.val + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (l ⊓ n - i - 1 + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact ((i : ℕ) + l ⊓ n - 1 < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact (Slice.length ⟨(i.val : ℤ), ((i.val + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n)) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) + 1 + (n - i - 1) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact ((i : ℕ) + l ⊓ n + (n - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  let z : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ (((A : ℝ* ^ [n, n])[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n + 1 - l ⊓ n] (((A : ℝ* ^ [n, n])[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) - ([i < n] ((1 : Fin (l ⊓ n) → ℝ*) * (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - i - 1) → ℝ*) : Fin n → ℝ*))
      ([i < n + 1 - l ⊓ n]
        ((0 : Fin i → ℝ*) ++ (z[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) := by
-- proof
  intro hFrows hFn hFpref hFpad hFrow hFwin hFden hFslice hFleft hFright z
  have hFprefOld : ∀ t : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((t : ℕ) : ℤ) + 1, 1⟩ n = t + 1) := by
    intro t
    refine ⟨?_⟩
    have hs : (⟨((0 : ℕ) : ℤ), ((t : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((t.val + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs]
    exact (hFpref t).out
  have hFrowOld : ∀ t : Fin (n - l ⊓ n + 1), Fact ((t : ℕ) + l ⊓ n - 1 < n) := fun t =>
    ⟨by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have hFwinOld : ∀ t : Fin (n - l ⊓ n + 1), Fact (Slice.length ⟨((t : ℕ) : ℤ), ((t : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro t
    refine ⟨?_⟩
    have hs : (⟨((t : ℕ) : ℤ), ((t : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨(t.val : ℤ), ((t.val + l ⊓ n : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs]
    apply (hFwin ⟨t, _⟩).out
    have := t.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have hL : l ⊓ n ≤ n := inf_le_right
  have hrows : l ⊓ n - 1 + (n + 1 - l ⊓ n) = n := hFrows.out
  have hstart (r : Fin n) : r.val + 1 - l = r.val + 1 - l ⊓ n := by
    have := r.isLt
    have := NeZero.pos l
    have := hL
    have := NeZero.pos n
    omega
  have hstop (r : Fin n) : n ⊓ (r + 1) = r + 1 :=
    Nat.min_eq_right (by have := r.isLt; omega)
  have hden (r : Fin n) :
    A[r, (r + 1 - l ⊓ n : ℕ): r + 1].exp.sum =
      A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum := by
    have hs : (⟨((r.val + 1 - l ⊓ n : ℕ) : ℤ), (r : ℤ) + 1, 1⟩ : Slice) =
        ⟨((r.val + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ := by
      have hmin : (n : ℤ) ⊓ ((r : ℤ) + 1) = (r : ℤ) + 1 := by
        have := r.isLt
        omega
      rw [hmin]
    simp only [GetElem.getElem]
    rw [hs]
  have hz (r : Fin n) (c : Fin (l ⊓ n)) :
    z r c =
      (if hr : r.val < l ⊓ n - 1 then
        if c.val < l ⊓ n - r.val - 1 then (-∞ : ℝ*)
        else ↑(A r ⟨c.val - (l ⊓ n - r.val - 1), by have := c.isLt; have := hL; omega⟩)
      else
        ↑(A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩)) - (A[r, (r + 1 - l ⊓ n : ℕ): r + 1].exp.sum.log : ℝ*) := by
    unfold z
    rw [Matrix.sub_apply, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    congr 1
    ·
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
      split_ifs
      all_goals
        simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast, Fin.cast]; omega)
          [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun,
            GetElem.getElem]
      all_goals
        (try split_ifs); try omega
      all_goals
        try rw [Vector.GetCast.eq.Get.of.Eq.fun]
      all_goals
        try simp only [Fin.cast]
      all_goals
        first
        | omega
        | exact mul_one (-∞ : ℝ*)
        | (
          erw [Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := r.val + 1)]
          simp only [Nat.zero_add]
          rfl)
        | (
          erw [Vector.GetGet_Slice.eq.Get_Add.fun]
          have hrow : (⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩ : Fin n) = r := by
            apply Fin.ext
            simp
            have := NeZero.pos l
            have := hL
            omega
          rw [hrow]
          try simp
          try omega)
        | (
          try simp only [LengthSlice.eq.SubMin]
          try omega)
      all_goals
        first
        | exact (hFpref ⟨r, by assumption⟩).out
        | (
          have hi : r.val - (l ⊓ n - 1) < n + 1 - l ⊓ n := by
            have := r.isLt
            have := hL
            have := NeZero.pos l
            have := NeZero.pos n
            omega
          convert (hFwin ⟨r.val - (l ⊓ n - 1), hi⟩).out
          simp
          omega)
        | (
          congr 1
          apply Fin.ext
          simp
          have := NeZero.pos l
          have := hL
          omega)
    ·
      change ((1 : Fin (l ⊓ n) → ℝ*) * (A[r, (r + 1 - l ⊓ n : ℕ): r + 1].exp.sum.log : ℝ*)) c =
        (A[r, (r + 1 - l ⊓ n : ℕ): r + 1].exp.sum.log : ℝ*)
      exact one_mul _
  have hrowsFact : Fact (l ⊓ n - 1 + (n - l ⊓ n + 1) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  let zD : ℝ ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([t < l ⊓ n - 1] ((0 : Fin (l ⊓ n - t - 1) → ℝ) ++ ((A[t]'(Fin.LtVal t))[:t + 1].exp : Fin (t + 1) → ℝ) : Fin (l ⊓ n) → ℝ))
      ([t < n - l ⊓ n + 1] ((A[t + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t))[t:t + l ⊓ n].exp : Fin (l ⊓ n) → ℝ)) :
      ℝ ^ [n, l ⊓ n]) / (([t < n] A[t, (t + 1 - l ⊓ n : ℕ): n ⊓ (t + 1)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  have hzD (r : Fin n) (c : Fin (l ⊓ n)) :
    zD r c =
      (if hr : r.val < l ⊓ n - 1 then
        if c.val < l ⊓ n - r.val - 1 then 0
        else Real.exp (A r ⟨c.val - (l ⊓ n - r.val - 1), by have := c.isLt; have := hL; omega⟩)
      else
        Real.exp (A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩)) / A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum := by
    have hrows' : l ⊓ n - 1 + (n - l ⊓ n + 1) = n := by
      have := NeZero.pos l
      have := hL
      have := NeZero.pos n
      omega
    have div_get (M : ℝ ^ [n, l ⊓ n]) (v : Fin n → ℝ) :
      (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
    unfold zD
    rw [div_get, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows']
    congr 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast, Fin.cast]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun,
          Function.exp, GetElem.getElem]
    all_goals
      (try split_ifs); try omega
    all_goals
      try rw [Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals
      try simp only [Fin.cast, Function.exp, Exp.exp]
    case neg =>
      have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
          ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [GetSliceFin hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      simp only [Nat.zero_add]
    case neg.h =>
      have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
          ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [hs, LengthSlice.eq.SubMin]
      omega
    all_goals
      try
        have hs : (⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
            ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        have hrow : (⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          have := NeZero.pos l
          have := hL
          omega
        rw [hrow]
        congr 2
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        omega
    all_goals
      try
        have hs : (⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
            ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [hs, LengthSlice.eq.SubMin]
        have := r.isLt
        have := hL
        omega
  have : NeZero (1 : ℕ) := ⟨by decide⟩
  have hpos (r : Fin n) : 0 < A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum := by
    have h := Matrix.Lt0SumExpGet (l := l) (u := 1) A r
    have hs : (⟨((r.val + 1 - l : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ : Slice) =
        ⟨((r.val + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ := by
      rw [hstart r]
    change 0 < Function.sum (Function.exp (A[r].getSliceFin ⟨((r.val + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩))
    rwa [← hs]
  have hvalid (r : Fin n) (c : Fin (l ⊓ n))
    (hc : l ⊓ n - 1 ≤ r.val ∨ l ⊓ n - r.val - 1 ≤ c.val) :
    (z r c).exp = (zD r c : ℝ*) := by
    rw [hz, hzD, hden]
    have hp := hpos r
    have hcoe (x : ℝ) : Hyperreal.exp (x : ℝ*) = (Real.exp x : ℝ*) := rfl
    split_ifs
    ·
      obtain hr' | hc' := hc
      · omega
      · omega
    ·
      rw [← Hyperreal.coe_sub, hcoe, Real.exp_sub, Real.exp_log hp]
    ·
      rw [← Hyperreal.coe_sub, hcoe, Real.exp_sub, Real.exp_log hp]
  have : Fact (l ⊓ n - 1 + (n - l ⊓ n + 1) = n) := hrowsFact
  have : ∀ t : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((t : ℕ) : ℤ) + 1, 1⟩ n = t + 1) :=
    hFprefOld
  have : ∀ t : Fin (n - l ⊓ n + 1), Fact ((t : ℕ) + l ⊓ n - 1 < n) := hFrowOld
  have : ∀ t : Fin (n - l ⊓ n + 1), Fact (Slice.length ⟨((t : ℕ) : ℤ), ((t : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) :=
    hFwinOld
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n)) := by
    intro i
    refine ⟨?_⟩
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by
      have hmin : n ⊓ (i + 1) = i + 1 := Nat.min_eq_right (by have := i.isLt; omega)
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
    have hs : (⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstop]
    rw [hs]
    exact (hFden i).out
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact ((i : ℕ) + l ⊓ n + (n - i - l ⊓ n) = n) := fun i =>
    ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have htf := tf (l := l) (n := n) A
  intro i j
  refine (htf i j).trans (XEq.of.Eq ?_)
  have hscat_bound
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1)) :
    l ⊓ n + j.val - i - 1 < l ⊓ n := by
    have := i.isLt
    have := j.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := hL
    simp only [Set.mem_Ioo] at hj
    omega
  have hscat :
    (Matrix.vstack
      ([t < l ⊓ n - 1]
        (((z[t]'(Fin.LtVal t))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ*).exp ++ (0 : Fin (n - t - 1) → ℝ*) : Fin n → ℝ*))
      ([t < n + 1 - l ⊓ n]
        ((0 : Fin t → ℝ*) ++ (z[(t : ℕ) + l ⊓ n - 1]'(by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - t - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) i j =
      if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
        (z i ⟨l ⊓ n + j.val - i - 1, hscat_bound hj⟩).exp
      else
        0 := by
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hi : i.val < l ⊓ n - 1 then
      have : Fact ((i : ℕ) + 1 + (n - i - 1) = n) := hFleft ⟨i.val, hi⟩
      rw [dite_eq_left hi]
      rw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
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
        have hrow : (⟨i.val, (hFn ⟨i.val, hi⟩).out⟩ : Fin n) = i := Fin.ext rfl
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
          omega
        rw [dite_eq_right hmem]
        simp
      all_goals try exact (hFleft ⟨i.val, hi⟩).out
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
            have := Nat.le_of_not_gt hi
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
  have hscatD :
    (Matrix.vstack
      ([t < l ⊓ n - 1]
        (((zD[t]'(Fin.LtVal t))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ) ++ (0 : Fin (n - t - 1) → ℝ) : Fin n → ℝ))
      ([t < n - l ⊓ n + 1]
        ((0 : Fin t → ℝ) ++ (zD[t + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - t - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) i j =
      if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
        zD i ⟨l ⊓ n + j.val - i - 1, hscat_bound hj⟩
      else
        0 := by
    have hrowsD : l ⊓ n - 1 + (n - l ⊓ n + 1) = n := hrowsFact.out
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsD]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> try omega
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast, Fin.cast]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try omega
    all_goals try intros
    all_goals
      try
        exfalso
        simp only [Set.mem_Ioo] at *
        omega
    all_goals
      try rw [Vector.GetGet_Slice.eq.Get_Add.fun]
    all_goals
      try
        congr 1
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        have := i.isLt
        have := j.isLt
        have := NeZero.pos n
        omega
    all_goals
      try
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        have := i.isLt
        have := j.isLt
        have := NeZero.pos n
        omega
  rw [hscat]
  refine Eq.trans (b := if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
      (zD i ⟨l ⊓ n + j.val - i.val - 1, hscat_bound hj⟩ : ℝ*) else 0) ?_ ?_
  ·
    rw [show
      ((Matrix.vstack
        ([t < l ⊓ n - 1]
          (((zD[t]'(Fin.LtVal t))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ) ++ (0 : Fin (n - t - 1) → ℝ) : Fin n → ℝ))
        ([t < n - l ⊓ n + 1]
          ((0 : Fin t → ℝ) ++ (zD[t + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - t - l ⊓ n) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) : ℝ* ^ [n, n]) i j =
        ↑((Matrix.vstack
          ([t < l ⊓ n - 1]
            (((zD[t]'(Fin.LtVal t))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ) ++ (0 : Fin (n - t - 1) → ℝ) : Fin n → ℝ))
          ([t < n - l ⊓ n + 1]
            ((0 : Fin t → ℝ) ++ (zD[t + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - t - l ⊓ n) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) i j) from rfl]
    rw [hscatD]
    split_ifs <;> rfl
  ·
    split_ifs with hj
    ·
      have hcol : l ⊓ n + j.val - i.val - 1 < l ⊓ n := hscat_bound hj
      apply Eq.symm
      apply hvalid i ⟨_, hcol⟩
      change l ⊓ n - 1 ≤ i.val ∨ l ⊓ n - i.val - 1 ≤ l ⊓ n + j.val - i.val - 1
      simp only [Set.mem_Ioo] at hj
      have := i.isLt
      have := j.isLt
      have := NeZero.pos l
      have := hL
      omega
    ·
      rfl

/--
Causal band-masked softmax in PyTorch block layout with a diagonal bias, stored in
log-sum-exp form. Each query attends to itself and the previous \(l-1\) keys,
with the diagonal entry shifted by \(H\). Unused prefix pads are \(-\infty\), which exponentiate to \(0\). The two
stacks scatter \(\exp(z)\) back onto the lower triangle. This is the biased
log-domain form of the
[Matrix PyTorch reassembly](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.main).
-/
@[path]
private lemma biased_lower_triangle
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ [n, n])
  (H : Fin n → ℝ) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (l ⊓ n - 1 + 1 = l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) < n) := fun i => ⟨Nat.lt_of_lt_of_le i.isLt inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    have hs : (⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - 1 - (i : ℕ) + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + l ⊓ n < n) := fun i => ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨(((i : ℕ) + 1 : ℕ) : ℤ), (((i : ℕ) + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨(i + 1 - l : ℕ), ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n)) := by
    intro i
    refine ⟨?_⟩
    have hstart : ((i + 1 - l : ℕ) : ℤ) = ((i.val + 1 - l ⊓ n : ℕ) : ℤ) := by
      have := i.isLt
      have := inf_le_right (a := l) (b := n)
      have := NeZero.pos l
      have := NeZero.pos n
      omega
    have hs : (⟨(i + 1 - l : ℕ), ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i.val + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstart]
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) + 1 + (n - 1 - i) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + 1 + l ⊓ n + (n - 1 - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos l; have := NeZero.pos n; omega⟩
  let z : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.hstack (0 : ℝ* ^ [n, l ⊓ n - 1]) ((((fun i : Fin n => (H i : ℝ*)) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ : ℝ* ^ [n, 1]) : ℝ* ^ [n, l ⊓ n]) + (Matrix.vstack
      ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ (((A : ℝ* ^ [n, n])[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:i + 1] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n - l ⊓ n] (((A : ℝ* ^ [n, n])[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) - ([i < n] ((1 : Fin (l ⊓ n) → ℝ*) * ((A + H • 1)[i, (i + 1 - l : ℕ):(i : ℤ) + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  (((A + H • 1 : ℝ ^ [n, n]) : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - 1 - i) → ℝ*) : Fin n → ℝ*))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ*) ++ (z[i + l ⊓ n]'(by have := i.isLt; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - 1 - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) := by
-- proof
  intro hrows hwidth hFn hFpref hFpad hFrow hFwin hFden hFslice hFleft hFright zS i j
  have hL : l ⊓ n ≤ n := inf_le_right
  let AH : ℝ ^ [n, n] := A + H • 1
  let zLT : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([t < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - t) → ℝ*) ++ (((AH : ℝ* ^ [n, n])[t]'(by have := t.isLt; have := hL; omega))[:t + 1] : Fin (t + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([t < n - l ⊓ n] (((AH : ℝ* ^ [n, n])[t + l ⊓ n]'(by have := t.isLt; omega))[t + 1:t + l ⊓ n + 1] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) - ([t < n] ((1 : Fin (l ⊓ n) → ℝ*) * (AH[t, (t + 1 - l : ℕ):(t : ℤ) + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  have hcast {p q : ℕ} [Fact (p = q)] (M : ℝ* ^ [n, p]) :
    (M : ℝ* ^ [n, q]) = Matrix.reindex (Equiv.refl (Fin n)) (finCongr (Fact.out : p = q)) M := by
    obtain rfl : p = q := Fact.out
    ext x y
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_refl]
  have hH (r : Fin n) (c : Fin (l ⊓ n)):
    (Matrix.hstack (0 : ℝ* ^ [n, l ⊓ n - 1]) ((((fun i : Fin n => (H i : ℝ*)) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ : ℝ* ^ [n, 1]) : ℝ* ^ [n, l ⊓ n]) r c =
      if (c : ℕ) = l ⊓ n - 1 then (H[r] : ℝ*) else 0 := by
    rw [hcast (p := l ⊓ n - 1 + 1) (q := l ⊓ n)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have htr : ((((((fun i : Fin n => (H i : ℝ*)) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ : ℝ* ^ [n, 1]) r 0) = (H[r] : ℝ*) ) := rfl
    if hc : (c : ℕ) = l ⊓ n - 1 then
      have hnot : ¬ (c : ℕ) < l ⊓ n - 1 := by omega
      rw [dite_eq_right hnot]
      have hz : (⟨(c : ℕ) - (l ⊓ n - 1), by have := c.isLt; omega⟩ : Fin 1) = 0 :=
        Fin.ext (by simp; omega)
      rw [hz]
      simp [hc, htr]
    else
      have hlt : (c : ℕ) < l ⊓ n - 1 := by have := c.isLt; omega
      rw [dite_eq_left hlt]
      simp [hc]
  have hstack (M : ℝ ^ [n, n]) (r : Fin n) (c : Fin (l ⊓ n)) :
    (Matrix.vstack
      ([t < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - t) → ℝ*) ++ (((M : ℝ* ^ [n, n])[t]'(by have := t.isLt; have := hL; omega))[:t + 1] : Fin (t + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([t < n - l ⊓ n] (((M : ℝ* ^ [n, n])[t + l ⊓ n]'(by have := t.isLt; omega))[t + 1:t + l ⊓ n + 1] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) r c =
      if h : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
        ((M r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      else (-∞ : ℝ*) := by
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : r.val < l ⊓ n then
      have : Fact (l ⊓ n - 1 - r.val + (r.val + 1) = l ⊓ n) := hFpad ⟨r.val, hr⟩
      rw [dite_eq_left hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hp : c.val < l ⊓ n - 1 - r.val then
        have hnot : ¬ ((c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n) := by omega
        rw [dite_eq_left (by simpa using hp), dite_eq_right hnot]
        all_goals try exact (hFpref ⟨r.val, hr⟩).out
        exact mul_one (-∞ : ℝ*)
      else
        rw [dite_eq_right (by simpa using hp)]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [GetSliceFin hs]
        erw [Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := r.val + 1)]
        simp only [Nat.zero_add]
        have hcond : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n := by omega
        rw [dite_eq_left hcond]
        apply congrArg (fun k => ((M : ℝ* ^ [n, n])[r] k))
        apply Fin.ext
        simp
        all_goals try first | exact (hFpref ⟨r.val, hr⟩).out | exact (hFpad ⟨r.val, hr⟩).out
        omega
    else
      rw [dite_eq_right hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      have hs : (⟨((r.val - l ⊓ n : ℕ) : ℤ) + 1, ((r.val - l ⊓ n : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
          ⟨((r.val - l ⊓ n + 1 : ℕ) : ℤ), ((r.val - l ⊓ n + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [GetSliceFin hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      have hidx : (r.val - l ⊓ n + l ⊓ n : ℕ) = r.val := by
        have := hL
        omega
      simp only [hidx, GetElem.getElem]
      have hrow' : (⟨r.val, r.isLt⟩ : Fin n) = r := Fin.ext rfl
      rw [hrow']
      have hcond : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n := by have := Nat.le_of_not_gt hr; omega
      rw [dite_eq_left hcond]
      apply congrArg (fun k => ((M : ℝ* ^ [n, n])[r] k))
      apply Fin.ext
      simp
      have := Nat.le_of_not_gt hr
      all_goals try first | exact (hFwin ⟨r.val - l ⊓ n, by have := r.isLt; have := Nat.le_of_not_gt hr; omega⟩).out | exact (hFrow ⟨r.val - l ⊓ n, by have := r.isLt; have := Nat.le_of_not_gt hr; omega⟩).out
      omega
  have hzS (r : Fin n) (c : Fin (l ⊓ n)) :
    zS r c =
      (if h : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
        ((AH r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      else (-∞ : ℝ*)) -
      (AH[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*) := by
    have add_get (M N : ℝ* ^ [n, l ⊓ n]) : (M + N) r c = M r c + N r c := rfl
    have hlog : (([t < n] ((1 : Fin (l ⊓ n) → ℝ*) * (AH[t, (t + 1 - l : ℕ):(t : ℤ) + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n]) r c) =
        (AH[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*) := by
      change ((1 : Fin (l ⊓ n) → ℝ*) * (AH[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*)) c =
        (AH[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*)
      exact one_mul _
    unfold zS
    rw [Matrix.sub_apply, add_get, hH, hstack A r c, hlog]
    congr 1
    if hcond : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
      rw [dite_eq_left hcond, dite_eq_left hcond]
      have hEq : ((c : ℕ) = l ⊓ n - 1) ↔ ((c : ℕ) + (r : ℕ) + 1 - l ⊓ n = (r : ℕ)) := by omega
      if hc : (c : ℕ) = l ⊓ n - 1 then
        have hcol : (c : ℕ) + (r : ℕ) + 1 - l ⊓ n = (r : ℕ) := hEq.mp hc
        rw [ite_eq_left hc]
        have hAH : AH r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ =
            A r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ + H[r] := by
          change (A + H • 1) r ⟨_, _⟩ = _
          rw [Matrix.Eq_Add_Ite_Get]
          simp [hcol]
        rw [hAH]
        rw [← Hyperreal.coe_add]
        exact congrArg (fun x : ℝ => (x : ℝ*)) (_root_.add_comm _ _)
      else
        have hcol : (c : ℕ) + (r : ℕ) + 1 - l ⊓ n ≠ (r : ℕ) := fun h => hc (hEq.mpr h)
        rw [ite_eq_right hc]
        have hAH : AH r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ =
            A r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ := by
          change (A + H • 1) r ⟨_, _⟩ = _
          rw [Matrix.Eq_Add_Ite_Get]
          simp [hcol]
        rw [hAH]
        simp
    else
      rw [dite_eq_right hcond, dite_eq_right hcond]
      have hc : (c : ℕ) ≠ l ⊓ n - 1 := by omega
      simp [hc]
  have hzLT (r : Fin n) (c : Fin (l ⊓ n)) :
    zLT r c =
      (if h : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
        ((AH r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      else (-∞ : ℝ*)) -
      (AH[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*) := by
    have hlog : (([t < n] ((1 : Fin (l ⊓ n) → ℝ*) * (AH[t, (t + 1 - l : ℕ):(t : ℤ) + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n]) r c) =
        (AH[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*) := by
      change ((1 : Fin (l ⊓ n) → ℝ*) * (AH[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*)) c =
        (AH[r, (r + 1 - l : ℕ):(r : ℤ) + 1].exp.sum.log : ℝ*)
      exact one_mul _
    unfold zLT
    rw [Matrix.sub_apply, hstack AH r c, hlog]
  have hzz : zS = zLT := by
    ext r c
    rw [hzS r c, hzLT r c]
  have hd := lower_triangle
    (l := l) (n := n) (A := AH)
  refine (hd i j).trans (XEq.of.Eq ?_)
  rw [hzz]

@[path]
private lemma biased_lower_triangle_tf
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ [n, n])
  (H : Fin n → ℝ) :
-- imply
  have : Fact (l ⊓ n - 1 + (n - l ⊓ n + 1) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : Fact (l ⊓ n - 1 + 1 = l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i.val + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (l ⊓ n - i - 1 + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact ((i : ℕ) + l ⊓ n - 1 < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact (Slice.length ⟨(i.val : ℤ), ((i.val + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n) - 1 + 1) := by
    intro i
    refine ⟨?_⟩
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by
      have hmin : n ⊓ (i + 1) = i + 1 := Nat.min_eq_right (by have := i.isLt; omega)
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
    have hs : (⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstop]
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin n, Fact (i + 1 - (i + 1 - l ⊓ n) - 1 + 1 = Slice.length ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by
      have hmin : n ⊓ (i + 1) = i + 1 := Nat.min_eq_right (by have := i.isLt; omega)
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
    have hs : (⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstop]
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    have hs : (⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) + 1 + (n - i - 1) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact ((i : ℕ) + l ⊓ n + (n - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  let z : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.hstack (0 : ℝ* ^ [n, l ⊓ n - 1]) ((((fun i : Fin n => (H i : ℝ*)) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ : ℝ* ^ [n, 1]) : ℝ* ^ [n, l ⊓ n]) + (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ (((A : ℝ* ^ [n, n])[(i : ℕ)]'(Fin.LtVal i))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n - l ⊓ n + 1] (((A : ℝ* ^ [n, n])[(i : ℕ) + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) - ([i < n] ((1 : Fin (l ⊓ n) → ℝ*) * ((A[i, ((i + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + 1)] + ((0 : Fin (i + 1 - (i + 1 - l ⊓ n) - 1) → ℝ) ++ H[i] • (1 : Fin 1 → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  (((A + H • 1 : ℝ ^ [n, n]) : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - i - 1) → ℝ*) : Fin n → ℝ*))
      ([i < n - l ⊓ n + 1]
        ((0 : Fin i → ℝ*) ++ (z[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) := by
-- proof
  intro hrows hwidth hFn hFpref hFsplit hFbotrow hFbot hFwin hFwin' hFscattop hFleft hFright zPub i j
  have hL : l ⊓ n ≤ n := inf_le_right
  have hWpos : 0 < l ⊓ n := lt_min (NeZero.pos l) (NeZero.pos n)
  let AH : ℝ ^ [n, n] := A + H • 1
  have : Fact (l ⊓ n - 1 + (n + 1 - l ⊓ n) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ t : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((t.val + 1 : ℕ) : ℤ), 1⟩ n = t + 1) := by
    intro t
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := t.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ t : Fin (n + 1 - l ⊓ n), Fact ((t : ℕ) + l ⊓ n - 1 < n) := fun t =>
    ⟨by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ t : Fin (n + 1 - l ⊓ n), Fact (Slice.length ⟨(t.val : ℤ), ((t.val + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro t
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := t.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ t : Fin (l ⊓ n - 1), Fact (l ⊓ n - t - 1 + (t + 1) = l ⊓ n) := fun t =>
    ⟨by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  let zS : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([t < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - t - 1) → ℝ*) ++ (((AH : ℝ* ^ [n, n])[(t : ℕ)]'(by have := t.isLt; have := inf_le_right (a := l) (b := n); omega))[:(t + 1 : ℕ)] : Fin (t + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([t < n + 1 - l ⊓ n] (((AH : ℝ* ^ [n, n])[(t : ℕ) + l ⊓ n - 1]'(by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[t:(t + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) - ([r < n] ((1 : Fin (l ⊓ n) → ℝ*) * (AH[r, (r + 1 - l ⊓ n : ℕ):r + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  have hcast {p q : ℕ} [Fact (p = q)] (M : ℝ* ^ [n, p]) :
    (M : ℝ* ^ [n, q]) = Matrix.reindex (Equiv.refl (Fin n)) (finCongr (Fact.out : p = q)) M := by
    obtain rfl : p = q := Fact.out
    ext x y
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_refl]
  have hH (r : Fin n) (c : Fin (l ⊓ n)):
    (Matrix.hstack (0 : ℝ* ^ [n, l ⊓ n - 1]) ((((fun i : Fin n => (H i : ℝ*)) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ : ℝ* ^ [n, 1]) : ℝ* ^ [n, l ⊓ n]) r c =
      if (c : ℕ) = l ⊓ n - 1 then (H[r] : ℝ*) else 0 := by
    rw [hcast (p := l ⊓ n - 1 + 1) (q := l ⊓ n)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have htr : (((((fun i : Fin n => (H i : ℝ*)) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ : ℝ* ^ [n, 1]) r 0) = (H[r] : ℝ*) := rfl
    if hc : (c : ℕ) = l ⊓ n - 1 then
      have hnot : ¬ (c : ℕ) < l ⊓ n - 1 := by omega
      rw [dite_eq_right hnot]
      have hz : (⟨(c : ℕ) - (l ⊓ n - 1), by have := c.isLt; omega⟩ : Fin 1) = 0 :=
        Fin.ext (by simp; omega)
      rw [hz]
      simp [hc, htr]
    else
      have hlt : (c : ℕ) < l ⊓ n - 1 := by have := c.isLt; omega
      rw [dite_eq_left hlt]
      simp [hc]
  have hstack (M : ℝ ^ [n, n]) (r : Fin n) (c : Fin (l ⊓ n)) :
    (Matrix.vstack
      ([t < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - t - 1) → ℝ*) ++ (((M : ℝ* ^ [n, n])[(t : ℕ)]'(Fin.LtVal t))[:(t + 1 : ℕ)] : Fin (t + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([t < n - l ⊓ n + 1] (((M : ℝ* ^ [n, n])[(t : ℕ) + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t))[t:(t + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) r c =
      if h : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
        ((M r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      else (-∞ : ℝ*) := by
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : r.val < l ⊓ n - 1 then
      have : Fact (l ⊓ n - r.val - 1 + (r.val + 1) = l ⊓ n) := hFsplit ⟨r.val, hr⟩
      have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ n = r.val + 1) := hFpref ⟨r.val, hr⟩
      rw [dite_eq_left hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hp : c.val < l ⊓ n - r.val - 1 then
        have hnot : ¬ ((c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n) := by omega
        rw [dite_eq_left (by simpa using hp), dite_eq_right hnot]
        all_goals try first | exact (hFsplit ⟨r.val, hr⟩).out | exact (hFpref ⟨r.val, hr⟩).out
        exact mul_one (-∞ : ℝ*)
      else
        rw [dite_eq_right (by simpa using hp)]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        erw [Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := r.val + 1)]
        simp only [Nat.zero_add]
        have hcond : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n := by omega
        rw [dite_eq_left hcond]
        apply congrArg (fun k => ((M : ℝ* ^ [n, n])[r] k))
        apply Fin.ext
        simp
        all_goals try first | exact (hFsplit ⟨r.val, hr⟩).out | exact (hFpref ⟨r.val, hr⟩).out
        omega
    else
      have ht : r.val - (l ⊓ n - 1) < n - l ⊓ n + 1 := by
        have := r.isLt
        have := Nat.le_of_not_gt hr
        have := hL
        omega
      have : Fact (Slice.length ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), (((r.val - (l ⊓ n - 1) : ℕ) + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) :=
        hFbot ⟨r.val - (l ⊓ n - 1), ht⟩
      rw [dite_eq_right hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      have hidx : r.val - (l ⊓ n - 1) + l ⊓ n - 1 = r.val := by
        have := Nat.le_of_not_gt hr
        have := NeZero.pos l
        have := hL
        omega
      have hcond : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n := by
        have := Nat.le_of_not_gt hr
        omega
      rw [dite_eq_left hcond]
      change ((M : ℝ* ^ [n, n]) ⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩
          ⟨r.val - (l ⊓ n - 1) + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩) =
        ((M r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      have hrowFin : (⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩ : Fin n) =
          ⟨r.val, r.isLt⟩ :=
        Fin.ext hidx
      have hcolFin :
        (⟨r.val - (l ⊓ n - 1) + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩ : Fin n) =
          ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ := by
        apply Fin.ext
        simp
        have := Nat.le_of_not_gt hr
        omega
      rw [hrowFin, hcolFin]
      all_goals try exact (hFbot ⟨r.val - (l ⊓ n - 1), ht⟩).out
      rfl
  have hstackS (M : ℝ ^ [n, n]) (r : Fin n) (c : Fin (l ⊓ n)) :
    (Matrix.vstack
      ([t < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - t - 1) → ℝ*) ++ (((M : ℝ* ^ [n, n])[(t : ℕ)]'(by have := t.isLt; have := inf_le_right (a := l) (b := n); omega))[:(t + 1 : ℕ)] : Fin (t + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([t < n + 1 - l ⊓ n] (((M : ℝ* ^ [n, n])[(t : ℕ) + l ⊓ n - 1]'(by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[t:(t + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ [n, l ⊓ n]) r c =
      if h : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
        ((M r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      else (-∞ : ℝ*) := by
    have hrowsS : l ⊓ n - 1 + (n + 1 - l ⊓ n) = n := by
      have := NeZero.pos l
      have := NeZero.pos n
      have := hL
      omega
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsS]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : r.val < l ⊓ n - 1 then
      have : Fact (l ⊓ n - r.val - 1 + (r.val + 1) = l ⊓ n) := hFsplit ⟨r.val, hr⟩
      have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ n = r.val + 1) := hFpref ⟨r.val, hr⟩
      rw [dite_eq_left hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hp : c.val < l ⊓ n - r.val - 1 then
        have hnot : ¬ ((c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n) := by omega
        rw [dite_eq_left (by simpa using hp), dite_eq_right hnot]
        all_goals try first | exact (hFsplit ⟨r.val, hr⟩).out | exact (hFpref ⟨r.val, hr⟩).out
        exact mul_one (-∞ : ℝ*)
      else
        rw [dite_eq_right (by simpa using hp)]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        erw [Vector.GetGet_Slice.eq.Get_Add.fun (a := 0) (b := r.val + 1)]
        simp only [Nat.zero_add]
        have hcond : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n := by omega
        rw [dite_eq_left hcond]
        apply congrArg (fun k => ((M : ℝ* ^ [n, n])[r] k))
        apply Fin.ext
        simp
        all_goals try first | exact (hFsplit ⟨r.val, hr⟩).out | exact (hFpref ⟨r.val, hr⟩).out
        omega
    else
      have ht : r.val - (l ⊓ n - 1) < n - l ⊓ n + 1 := by
        have := r.isLt
        have := Nat.le_of_not_gt hr
        have := hL
        omega
      have : Fact (Slice.length ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), (((r.val - (l ⊓ n - 1) : ℕ) + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) :=
        hFbot ⟨r.val - (l ⊓ n - 1), ht⟩
      rw [dite_eq_right hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      have hidx : r.val - (l ⊓ n - 1) + l ⊓ n - 1 = r.val := by
        have := Nat.le_of_not_gt hr
        have := NeZero.pos l
        have := hL
        omega
      have hcond : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n := by
        have := Nat.le_of_not_gt hr
        omega
      rw [dite_eq_left hcond]
      change ((M : ℝ* ^ [n, n]) ⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩
          ⟨r.val - (l ⊓ n - 1) + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩) =
        ((M r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      have hrowFin : (⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩ : Fin n) =
          ⟨r.val, r.isLt⟩ :=
        Fin.ext hidx
      have hcolFin :
        (⟨r.val - (l ⊓ n - 1) + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩ : Fin n) =
          ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ := by
        apply Fin.ext
        simp
        have := Nat.le_of_not_gt hr
        omega
      rw [hrowFin, hcolFin]
      all_goals try exact (hFbot ⟨r.val - (l ⊓ n - 1), ht⟩).out
      rfl
  have hdenEq (r : Fin n) :
    AH[r, (r + 1 - l ⊓ n : ℕ): r + 1].exp.sum =
      AH[r, ((r + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((r : ℤ) + 1)].exp.sum := by
    have hs : (⟨((r.val + 1 - l ⊓ n : ℕ) : ℤ), (r : ℤ) + 1, 1⟩ : Slice) =
        ⟨((r.val + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ := by
      have hmin : (n : ℤ) ⊓ ((r : ℤ) + 1) = (r : ℤ) + 1 := by
        have := r.isLt
        omega
      rw [hmin]
    simp only [GetElem.getElem]
    rw [hs]
  have hlog (r : Fin n) :
    (A[r, ((r + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((r : ℤ) + 1)] + ((0 : Fin (r + 1 - (r + 1 - l ⊓ n) - 1) → ℝ) ++ H[r] • (1 : Fin 1 → ℝ) : Fin _ → ℝ)).exp.sum =
      AH[r, ((r + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((r : ℤ) + 1)].exp.sum := by
    have hstop : (n : ℤ) ⊓ ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by
      have hmin : n ⊓ (r + 1) = r + 1 := Nat.min_eq_right (by have := r.isLt; omega)
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
    have hslice : (⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ : Slice) =
        ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), ((r + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstop]
    have hlen_sub : Slice.length ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ n =
        r + 1 - (r + 1 - l ⊓ n) := by
      have hlen := (hFwin r).out
      omega
    rw [Function.sum, Function.sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Pi.add_apply, Function.exp]
    have ht : (t : ℕ) < r + 1 - (r + 1 - l ⊓ n) :=
      Nat.lt_of_lt_of_eq t.isLt hlen_sub
    have htn : r + 1 - l ⊓ n + (t : ℕ) < n := by
      have := r.isLt
      have := NeZero.pos l
      have := NeZero.pos n
      omega
    have hLb : A[r].getSliceFin ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ t =
        A r ⟨r + 1 - l ⊓ n + (t : ℕ), htn⟩ := by
      rw [GetSliceFin hslice]
      rw [GetGet_Slice.eq.Get_Add.fun]
      rfl
    have hR' : AH[r].getSliceFin ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ t =
        AH r ⟨r + 1 - l ⊓ n + (t : ℕ), htn⟩ := by
      rw [GetSliceFin hslice]
      rw [GetGet_Slice.eq.Get_Add.fun]
      rfl
    have hbias :
      (((0 : Fin (r + 1 - (r + 1 - l ⊓ n) - 1) → ℝ) ++ H[r] • (1 : Fin 1 → ℝ) : Fin _ → ℝ) :
          Fin (Slice.length ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ n) → ℝ) t =
        if (t : ℕ) = r + 1 - (r + 1 - l ⊓ n) - 1 then H[r] else 0 := by
      have hlen := (hFwin r).out
      have hcastB :=
        Vector.GetCast.eq.Get.of.Eq.fun hlen.symm
          ((0 : Fin (r + 1 - (r + 1 - l ⊓ n) - 1) → ℝ) ++ H[r] • (1 : Fin 1 → ℝ)) t
      rw [hcastB, GetAppend.eq.Ite_Get.fun]
      simp only [Fin.val_cast]
      if ht0 : (t : ℕ) < r + 1 - (r + 1 - l ⊓ n) - 1 then
        rw [dite_eq_left ht0]
        have hne : (t : ℕ) ≠ r + 1 - (r + 1 - l ⊓ n) - 1 := by omega
        simp [hne]
      else
        rw [dite_eq_right ht0]
        have heq : (t : ℕ) = r + 1 - (r + 1 - l ⊓ n) - 1 := by
          have := t.isLt
          omega
        have hidx_lt : (t : ℕ) - (r + 1 - (r + 1 - l ⊓ n) - 1) < 1 := by
          have := t.isLt
          omega
        have hidx : (⟨(t : ℕ) - (r + 1 - (r + 1 - l ⊓ n) - 1), hidx_lt⟩ : Fin 1) = 0 :=
          Fin.ext (by simp; omega)
        rw [hidx]
        simp [heq]
    have hte : (if (⟨r + 1 - l ⊓ n + (t : ℕ), htn⟩ : Fin n).val = r.val then H[r] else 0) =
        if (t : ℕ) = r + 1 - (r + 1 - l ⊓ n) - 1 then H[r] else 0 := by
      have hiff : r + 1 - l ⊓ n + (t : ℕ) = (r : ℕ) ↔ (t : ℕ) = r + 1 - (r + 1 - l ⊓ n) - 1 := by
        have := r.isLt
        have := NeZero.pos l
        have := NeZero.pos n
        omega
      if ht0 : (t : ℕ) = r + 1 - (r + 1 - l ⊓ n) - 1 then
        have hcol : r + 1 - l ⊓ n + (t : ℕ) = (r : ℕ) := hiff.mpr ht0
        rw [ite_eq_left hcol, ite_eq_left ht0]
      else
        have hcol : r + 1 - l ⊓ n + (t : ℕ) ≠ (r : ℕ) := fun h => ht0 (hiff.mp h)
        rw [ite_eq_right hcol, ite_eq_right ht0]
    change Real.exp (A[r].getSliceFin ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ t + (((0 : Fin (r + 1 - (r + 1 - l ⊓ n) - 1) → ℝ) ++ H[r] • (1 : Fin 1 → ℝ) : Fin _ → ℝ) : Fin (Slice.length ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ n) → ℝ) t) =
      Real.exp (AH[r].getSliceFin ⟨((r + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((r : ℤ) + 1), 1⟩ t)
    rw [hLb, hbias, hR']
    have hAH : AH r ⟨r + 1 - l ⊓ n + (t : ℕ), htn⟩ =
        A r ⟨r + 1 - l ⊓ n + (t : ℕ), htn⟩ + if (⟨r + 1 - l ⊓ n + (t : ℕ), htn⟩ : Fin n).val = r.val then H[r] else 0 := by
      change (A + H • 1) r ⟨_, _⟩ = _
      rw [Matrix.Eq_Add_Ite_Get]
    rw [hAH, hte]
  have hzPub (r : Fin n) (c : Fin (l ⊓ n)) :
    zPub r c =
      (if h : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
        ((AH r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      else (-∞ : ℝ*)) -
      (AH[r, (r + 1 - l ⊓ n : ℕ):r + 1].exp.sum.log : ℝ*) := by
    have add_get (M N : ℝ* ^ [n, l ⊓ n]) : (M + N) r c = M r c + N r c := rfl
    have hlogc : (([t < n] ((1 : Fin (l ⊓ n) → ℝ*) * ((A[t, ((t + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((t : ℤ) + 1)] + ((0 : Fin (t + 1 - (t + 1 - l ⊓ n) - 1) → ℝ) ++ H[t] • (1 : Fin 1 → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n]) r c) =
        (AH[r, (r + 1 - l ⊓ n : ℕ):r + 1].exp.sum.log : ℝ*) := by
      change ((1 : Fin (l ⊓ n) → ℝ*) * ((A[r, ((r + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((r : ℤ) + 1)] + ((0 : Fin (r + 1 - (r + 1 - l ⊓ n) - 1) → ℝ) ++ H[r] • (1 : Fin 1 → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*)) c =
        (AH[r, (r + 1 - l ⊓ n : ℕ):r + 1].exp.sum.log : ℝ*)
      rw [hlog, ← hdenEq]
      exact one_mul _
    unfold zPub
    rw [Matrix.sub_apply, add_get, hH, hstack A r c, hlogc]
    congr 1
    if hcond : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
      rw [dite_eq_left hcond, dite_eq_left hcond]
      have hEq : ((c : ℕ) = l ⊓ n - 1) ↔ ((c : ℕ) + (r : ℕ) + 1 - l ⊓ n = (r : ℕ)) := by omega
      if hc : (c : ℕ) = l ⊓ n - 1 then
        have hcol : (c : ℕ) + (r : ℕ) + 1 - l ⊓ n = (r : ℕ) := hEq.mp hc
        rw [ite_eq_left hc]
        have hAH : AH r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ =
            A r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ + H[r] := by
          change (A + H • 1) r ⟨_, _⟩ = _
          rw [Matrix.Eq_Add_Ite_Get]
          simp [hcol]
        rw [hAH, ← Hyperreal.coe_add]
        exact congrArg (fun x : ℝ => (x : ℝ*)) (_root_.add_comm _ _)
      else
        have hcol : (c : ℕ) + (r : ℕ) + 1 - l ⊓ n ≠ (r : ℕ) := fun h => hc (hEq.mpr h)
        rw [ite_eq_right hc]
        have hAH : AH r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ =
            A r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ := by
          change (A + H • 1) r ⟨_, _⟩ = _
          rw [Matrix.Eq_Add_Ite_Get]
          simp [hcol]
        rw [hAH]
        simp
    else
      rw [dite_eq_right hcond, dite_eq_right hcond]
      have hc : (c : ℕ) ≠ l ⊓ n - 1 := by omega
      simp [hc]
  have hzS (r : Fin n) (c : Fin (l ⊓ n)) :
    zS r c =
      (if h : (c : ℕ) + (r : ℕ) + 1 ≥ l ⊓ n then
        ((AH r ⟨(c : ℕ) + (r : ℕ) + 1 - l ⊓ n, by have := c.isLt; have := r.isLt; omega⟩ : ℝ) : ℝ*)
      else (-∞ : ℝ*)) -
      (AH[r, (r + 1 - l ⊓ n : ℕ):r + 1].exp.sum.log : ℝ*) := by
    have hlogc : (([t < n] ((1 : Fin (l ⊓ n) → ℝ*) * (AH[t, (t + 1 - l ⊓ n : ℕ):t + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n]) r c) =
        (AH[r, (r + 1 - l ⊓ n : ℕ):r + 1].exp.sum.log : ℝ*) := by
      change ((1 : Fin (l ⊓ n) → ℝ*) * (AH[r, (r + 1 - l ⊓ n : ℕ):r + 1].exp.sum.log : ℝ*)) c =
        (AH[r, (r + 1 - l ⊓ n : ℕ):r + 1].exp.sum.log : ℝ*)
      exact one_mul _
    unfold zS
    rw [Matrix.sub_apply, hstackS AH r c, hlogc]
  have hzz : zPub = zS := by
    ext r c
    rw [hzPub r c, hzS r c]
  have hd := lower_triangle_tf
    (l := l) (n := n) (A := AH)
  refine (hd i j).trans (XEq.of.Eq ?_)
  have hscat_bound
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1)) :
    l ⊓ n + j.val - i - 1 < l ⊓ n := by
    have := i.isLt
    have := j.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := hL
    simp only [Set.mem_Ioo] at hj
    omega
  have : ∀ t : Fin (n + 1 - l ⊓ n), Fact ((t : ℕ) + l ⊓ n + (n - t - l ⊓ n) = n) := fun t =>
    ⟨by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have hscatS :
    (Matrix.vstack
      ([t < l ⊓ n - 1]
        (((zS[t]'(Fin.LtVal t))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ*).exp ++ (0 : Fin (n - t - 1) → ℝ*) : Fin n → ℝ*))
      ([t < n + 1 - l ⊓ n]
        ((0 : Fin t → ℝ*) ++ (zS[(t : ℕ) + l ⊓ n - 1]'(by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - t - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) i j =
      if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
        (zS i ⟨l ⊓ n + j.val - i - 1, hscat_bound hj⟩).exp
      else
        0 := by
    have hrowsS : l ⊓ n - 1 + (n + 1 - l ⊓ n) = n := by
      have := NeZero.pos l
      have := NeZero.pos n
      have := hL
      omega
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsS]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hi : i.val < l ⊓ n - 1 then
      have : Fact ((i : ℕ) + 1 + (n - i - 1) = n) := hFleft ⟨i.val, hi⟩
      rw [dite_eq_left hi]
      rw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hjL : j.val < i.val + 1 then
        have hlen : Slice.length ⟨((l ⊓ n - i.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i.val + 1 :=
          (hFscattop ⟨i.val, hi⟩).out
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
        have hrow : (⟨i.val, (hFn ⟨i.val, hi⟩).out⟩ : Fin n) = i := Fin.ext rfl
        simp only [GetElem.getElem]
        rw [hrow]
        apply congrArg Hyperreal.exp
        apply congrArg (zS i)
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        omega
      else
        rw [dite_eq_right (by have := (hFscattop ⟨i.val, hi⟩).out; omega)]
        have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          omega
        rw [dite_eq_right hmem]
        simp
      all_goals try exact (hFleft ⟨i.val, hi⟩).out
    else
      have hi' : i.val - (l ⊓ n - 1) < n + 1 - l ⊓ n := by
        have := i.isLt
        have := hL
        have := NeZero.pos l
        have := NeZero.pos n
        omega
      rw [dite_eq_right hi]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      rotate_left
      ·
        have := i.isLt
        have := Nat.le_of_not_gt hi
        have := hL
        omega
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
            have := Nat.le_of_not_gt hi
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
          apply congrArg (zS i)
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
  have hscatPub :
    (Matrix.vstack
      ([t < l ⊓ n - 1]
        (((zPub[t]'(Fin.LtVal t))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ*).exp ++ (0 : Fin (n - t - 1) → ℝ*) : Fin n → ℝ*))
      ([t < n - l ⊓ n + 1]
        ((0 : Fin t → ℝ*) ++ (zPub[t + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - t - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) i j =
      if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
        (zPub i ⟨l ⊓ n + j.val - i - 1, hscat_bound hj⟩).exp
      else
        0 := by
    have hrowsB : l ⊓ n - 1 + (n - l ⊓ n + 1) = n := hrows.out
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsB]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hi : i.val < l ⊓ n - 1 then
      have : Fact ((i : ℕ) + 1 + (n - i - 1) = n) := hFleft ⟨i.val, hi⟩
      rw [dite_eq_left hi]
      rw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hjL : j.val < i.val + 1 then
        have hlen : Slice.length ⟨((l ⊓ n - i.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i.val + 1 :=
          (hFscattop ⟨i.val, hi⟩).out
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
        have hrow : (⟨i.val, (hFn ⟨i.val, hi⟩).out⟩ : Fin n) = i := Fin.ext rfl
        simp only [GetElem.getElem]
        rw [hrow]
        apply congrArg Hyperreal.exp
        apply congrArg (zPub i)
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        omega
      else
        rw [dite_eq_right (by have := (hFscattop ⟨i.val, hi⟩).out; omega)]
        have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          omega
        rw [dite_eq_right hmem]
        simp
      all_goals try exact (hFleft ⟨i.val, hi⟩).out
    else
      have hi' : i.val - (l ⊓ n - 1) < n - l ⊓ n + 1 := by
        have := i.isLt
        have := hL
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
            have := Nat.le_of_not_gt hi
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
          apply congrArg (zPub i)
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
  rw [hscatS, hscatPub, hzz]

@[path]
private lemma bilinear_matrix_attention_biased_lower_triangle
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
  {d : ℕ}
-- given
  (Q K : ℝ ^ [n, d])
  (W : ℝ ^ [d, d])
  (H : Fin n → ℝ) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (l ⊓ n - 1 + 1 = l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) < n) := fun i => ⟨Nat.lt_of_lt_of_le i.isLt inf_le_right⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    have hs : (⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - 1 - (i : ℕ) + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + l ⊓ n < n) := fun i => ⟨by have := i.isLt; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hs : (⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨(((i : ℕ) + 1 : ℕ) : ℤ), (((i : ℕ) + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨(i + 1 - l : ℕ), ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n)) := by
    intro i
    refine ⟨?_⟩
    have hstart : ((i + 1 - l : ℕ) : ℤ) = ((i.val + 1 - l ⊓ n : ℕ) : ℤ) := by
      have := i.isLt
      have := inf_le_right (a := l) (b := n)
      have := NeZero.pos l
      have := NeZero.pos n
      omega
    have hs : (⟨(i + 1 - l : ℕ), ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i.val + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstart]
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    omega
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n), Fact ((i : ℕ) + 1 + (n - 1 - i) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact ((i : ℕ) + 1 + l ⊓ n + (n - 1 - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := inf_le_right (a := l) (b := n); have := NeZero.pos l; have := NeZero.pos n; omega⟩
  let z : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.hstack (0 : ℝ* ^ [n, l ⊓ n - 1]) ((((fun i : Fin n => (H i : ℝ*)) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ : ℝ* ^ [n, 1]) : ℝ* ^ [n, l ⊓ n]) + (Matrix.vstack
      ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ (fun k : Fin (i + 1) => ((Q[i]'(by have := i.isLt; exact Nat.lt_of_lt_of_le this (inf_le_right (a := l) (b := n))) ᵥ* W ᵥ* (K[:i + 1] : Fin (i + 1) → Fin d → ℝ)ᵀ) k : ℝ*)) : Fin (l ⊓ n) → ℝ*))
      ([i < n - l ⊓ n] (fun k : Fin (l ⊓ n) => ((Q[i + l ⊓ n]'(by have := i.isLt; omega) ᵥ* W ᵥ* (K[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ) k : ℝ*))) :
      ℝ* ^ [n, l ⊓ n]) - ([i < n] ((1 : Fin (l ⊓ n) → ℝ*) * ((Q * W * Kᵀ + H • 1)[i, (i + 1 - l : ℕ):(i : ℤ) + 1].exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  (((Q * W * Kᵀ + H • 1 : ℝ ^ [n, n]) : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - 1 - i) → ℝ*) : Fin n → ℝ*))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ*) ++ (z[i + l ⊓ n]'(by have := i.isLt; omega) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - 1 - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ z
  have hb1 (i : Fin (l ⊓ n)) :
    (Q[i]'(by have := i.isLt; exact Nat.lt_of_lt_of_le this (inf_le_right (a := l) (b := n)))
        ᵥ* W ᵥ* (K[:i + 1] : Fin (i + 1) → Fin d → ℝ)ᵀ : Fin (i + 1) → ℝ) =
      (((Q * W * Kᵀ)[i]'(by have := i.isLt; exact Nat.lt_of_lt_of_le this (inf_le_right (a := l) (b := n))))[:i + 1] :
        Fin (i + 1) → ℝ) :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength (m := (i : ℕ) + 1) (s := ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ) + 1, 1⟩) Q K W
      ⟨(i : ℕ), by have := i.isLt; exact Nat.lt_of_lt_of_le this (inf_le_right (a := l) (b := n))⟩ Fact.out
  have hb2 (i : Fin (n - l ⊓ n)) :
    (Q[i + l ⊓ n]'(by have := i.isLt; omega)
        ᵥ* W ᵥ* (K[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ : Fin (l ⊓ n) → ℝ) =
      (((Q * W * Kᵀ)[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → ℝ) :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength (m := l ⊓ n) (s := ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ) + 1, 1⟩) Q K W
      ⟨(i : ℕ) + l ⊓ n, by have := i.isLt; omega⟩ Fact.out
  have hb1' (i : Fin (l ⊓ n)) :
    (fun k : Fin (i + 1) => ((Q[i]'(by have := i.isLt; exact Nat.lt_of_lt_of_le this (inf_le_right (a := l) (b := n)))
        ᵥ* W ᵥ* (K[:i + 1] : Fin (i + 1) → Fin d → ℝ)ᵀ) k : ℝ*)) =
      ((((Q * W * Kᵀ : ℝ ^ [n, n]) : ℝ* ^ [n, n])[i]'(by have := i.isLt; exact Nat.lt_of_lt_of_le this (inf_le_right (a := l) (b := n))))[:i + 1] :
        Fin (i + 1) → ℝ*) := by
    rw [hb1]
    funext k
    simp only [GetElem.getElem]
    erw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals first | exact Fact.out | (dsimp [Function.getSliceFin]; rfl) | rfl
  have hb2' (i : Fin (n - l ⊓ n)) :
    (fun k : Fin (l ⊓ n) => ((Q[i + l ⊓ n]'(by have := i.isLt; omega)
        ᵥ* W ᵥ* (K[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ) k : ℝ*)) =
      ((((Q * W * Kᵀ : ℝ ^ [n, n]) : ℝ* ^ [n, n])[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1] :
        Fin (l ⊓ n) → ℝ*) := by
    rw [hb2]
    funext k
    simp only [GetElem.getElem]
    erw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals first | exact Fact.out | (dsimp [Function.getSliceFin]; rfl) | rfl
  dsimp only [z]
  simp only [hb1']
  have hbot :
    ([i < n - l ⊓ n] (fun k : Fin (l ⊓ n) => ((Q[i + l ⊓ n]'(by have := i.isLt; omega)
        ᵥ* W ᵥ* (K[i + 1:i + l ⊓ n + 1] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ) k : ℝ*)) :
      ℝ* ^ [n - l ⊓ n, l ⊓ n]) =
    ([i < n - l ⊓ n] ((((Q * W * Kᵀ : ℝ ^ [n, n]) : ℝ* ^ [n, n])[i + l ⊓ n]'(by have := i.isLt; omega))[i + 1:i + l ⊓ n + 1] :
      Fin (l ⊓ n) → ℝ*) : ℝ* ^ [n - l ⊓ n, l ⊓ n]) := by
    ext i k
    exact congrFun (hb2' i) k
  rw [hbot]
  exact biased_lower_triangle (l := l) (n := n) (A := Q * W * Kᵀ) (H := H)

@[path]
private lemma bilinear_matrix_attention_biased_lower_triangle_tf
  [NeZero (n : ℕ)]
  [NeZero (l : ℕ)]
  {d : ℕ}
-- given
  (Q K : ℝ ^ [n, d])
  (W : ℝ ^ [d, d])
  (H : Fin n → ℝ) :
-- imply
  have : Fact (l ⊓ n - 1 + (n - l ⊓ n + 1) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : Fact (l ⊓ n - 1 + 1 = l ⊓ n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i.val + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (l ⊓ n - i - 1 + (i + 1) = l ⊓ n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact ((i : ℕ) + l ⊓ n - 1 < n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact (Slice.length ⟨(i.val : ℤ), ((i.val + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin n, Fact (Slice.length ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n) - 1 + 1) := by
    intro i
    refine ⟨?_⟩
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by
      have hmin : n ⊓ (i + 1) = i + 1 := Nat.min_eq_right (by have := i.isLt; omega)
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
    have hs : (⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstop]
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin n, Fact (i + 1 - (i + 1 - l ⊓ n) - 1 + 1 = Slice.length ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by
      have hmin : n ⊓ (i + 1) = i + 1 := Nat.min_eq_right (by have := i.isLt; omega)
      rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
    have hs : (⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩ : Slice) =
        ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstop]
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = i + 1) := by
    intro i
    refine ⟨?_⟩
    have hs : (⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((l ⊓ n - i - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := i.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact ((i : ℕ) + 1 + (n - i - 1) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  have : ∀ i : Fin (n - l ⊓ n + 1), Fact ((i : ℕ) + l ⊓ n + (n - i - l ⊓ n) = n) := fun i => ⟨by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; have := inf_le_right (a := l) (b := n); omega⟩
  let z : ℝ* ^ [n, l ⊓ n] :=
    (Matrix.hstack (0 : ℝ* ^ [n, l ⊓ n - 1]) ((((fun i : Fin n => (H i : ℝ*)) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ : ℝ* ^ [n, 1]) : ℝ* ^ [n, l ⊓ n]) + (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ (fun k : Fin (i + 1) => ((Q[i]'(Fin.LtVal i) ᵥ* W ᵥ* (K[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ) k : ℝ*)) : Fin (l ⊓ n) → ℝ*))
      ([i < n - l ⊓ n + 1] (fun k : Fin (l ⊓ n) => ((Q[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i) ᵥ* W ᵥ* (K[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ) k : ℝ*))) :
      ℝ* ^ [n, l ⊓ n]) - ([i < n] ((1 : Fin (l ⊓ n) → ℝ*) * ((Q[i] ᵥ* W ᵥ* K[((i + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + 1)]ᵀ + ((0 : Fin (i + 1 - (i + 1 - l ⊓ n) - 1) → ℝ) ++ H[i] • (1 : Fin 1 → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*)) : ℝ* ^ [n, l ⊓ n])
  (((Q * W * Kᵀ + H • 1 : ℝ ^ [n, n]) : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    (Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ*).exp ++ (0 : Fin (n - i - 1) → ℝ*) : Fin n → ℝ*))
      ([i < n - l ⊓ n + 1]
        ((0 : Fin i → ℝ*) ++ (z[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i) : Fin (l ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ [n, n]) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ z
  have hb1 (i : Fin (l ⊓ n - 1)) :
    (Q[i]'(Fin.LtVal i) ᵥ* W ᵥ* (K[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ : Fin (i + 1) → ℝ) =
      (((Q * W * Kᵀ)[i]'(Fin.LtVal i))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ) :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength (m := (i : ℕ) + 1) (s := ⟨((0 : ℕ) : ℤ), ((i.val + 1 : ℕ) : ℤ), 1⟩) Q K W
      ⟨(i : ℕ), Fin.LtVal i⟩ Fact.out
  have hb2 (i : Fin (n - l ⊓ n + 1)) :
    (Q[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i) ᵥ* W ᵥ* (K[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ :
        Fin (l ⊓ n) → ℝ) =
      (((Q * W * Kᵀ)[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ) :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul.EqLength (m := l ⊓ n) (s := ⟨(i.val : ℤ), ((i.val + l ⊓ n : ℕ) : ℤ), 1⟩) Q K W
      ⟨(i : ℕ) + l ⊓ n - 1, Fin.LtSubAddVal_Min i⟩ Fact.out
  have hden (i : Fin n) :
    Q[i] ᵥ* W ᵥ* K[((i + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + 1)]ᵀ =
      (Q * W * Kᵀ)[i, ((i + 1 - l ⊓ n : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + 1)] :=
    VecMul_TGetSliceFin.eq.GetSliceFinGetMulMul Q K W i ⟨((i + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + 1), 1⟩
  have hb1' (i : Fin (l ⊓ n - 1)) :
    (fun k : Fin (i + 1) => ((Q[i]'(Fin.LtVal i) ᵥ* W ᵥ* (K[:(i + 1 : ℕ)] : Fin (i + 1) → Fin d → ℝ)ᵀ) k : ℝ*)) =
      ((((Q * W * Kᵀ : ℝ ^ [n, n]) : ℝ* ^ [n, n])[(i : ℕ)]'(Fin.LtVal i))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) := by
    rw [hb1]
    funext k
    simp only [GetElem.getElem]
    erw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals first | exact Fact.out | (dsimp [Function.getSliceFin]; rfl) | rfl
  have hb2' (i : Fin (n - l ⊓ n + 1)) :
    (fun k : Fin (l ⊓ n) => ((Q[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i) ᵥ* W ᵥ* (K[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ) k : ℝ*)) =
      ((((Q * W * Kᵀ : ℝ ^ [n, n]) : ℝ* ^ [n, n])[(i : ℕ) + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i))[i:(i + l ⊓ n : ℕ)] :
        Fin (l ⊓ n) → ℝ*) := by
    rw [hb2]
    funext k
    simp only [GetElem.getElem]
    erw [Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals first | exact Fact.out | (dsimp [Function.getSliceFin]; rfl) | rfl
  dsimp only [z]
  simp only [hb1']
  have hbot :
    ([i < n - l ⊓ n + 1] (fun k : Fin (l ⊓ n) => ((Q[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i)
        ᵥ* W ᵥ* (K[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → Fin d → ℝ)ᵀ) k : ℝ*)) :
      ℝ* ^ [n - l ⊓ n + 1, l ⊓ n]) =
    ([i < n - l ⊓ n + 1] ((((Q * W * Kᵀ : ℝ ^ [n, n]) : ℝ* ^ [n, n])[(i : ℕ) + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i))[i:(i + l ⊓ n : ℕ)] :
      Fin (l ⊓ n) → ℝ*) : ℝ* ^ [n - l ⊓ n + 1, l ⊓ n]) := by
    ext i k
    exact congrFun (hb2' i) k
  rw [hbot]
  simp_rw [hden]
  exact biased_lower_triangle_tf (l := l) (n := n) (A := Q * W * Kᵀ) (H := H)


-- created on 2021-12-29
-- updated on 2026-12-22
