import Lemma.Fin.LtSubAddVal_Min
import Lemma.Fin.LtVal
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexReflFin_FinCongr.Eq
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Def.Type.Type
open Matrix Hyperreal List Vector Fin Set
open scoped Matrix Transpose
set_option maxHeartbeats 950000


private lemma slice_congr {m : ℕ} {s t : Slice}
-- given
  (h : s = t) (x : Fin m → ℝ) (j : Fin (s.length m)) :
-- imply
  x.getSliceFin s j = x.getSliceFin t ⟨j.val, by simpa only [← h] using j.isLt⟩ := by
-- proof
  subst h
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
      rw [slice_congr hs]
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
        rw [slice_congr hs]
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
          rw [slice_congr hs]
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
        rw [slice_congr hs]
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
        rw [slice_congr hs]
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
        rw [slice_congr hs]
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

set_option maxHeartbeats 950000


private lemma getSliceFin_congr {m : ℕ} {s t : Slice}
-- given
  (h : s = t) (x : Fin m → ℝ) (j : Fin (s.length m)) :
-- imply
  x.getSliceFin s j = x.getSliceFin t ⟨j.val, by simpa only [← h] using j.isLt⟩ := by
-- proof
  subst h
  rfl

/--
Causal band-masked softmax in TensorFlow block layout, stored in log-sum-exp form.
Each query attends to itself and the previous \(l-1\) keys. Unused prefix pads
are \(0\). The two stacks scatter \(\exp(z)\) back onto the lower triangle.
This is the log-domain form of the
[Matrix TensorFlow reassembly](?lemma=Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append.tf).
-/
@[path]
private lemma log_sum_exp_tf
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
      ([i < l ⊓ n - 1] ((0 : Fin (l ⊓ n - i - 1) → ℝ) ++ ((A[i]'(Fin.LtVal i))[:i + 1] : Fin (i + 1) → ℝ) : Fin (l ⊓ n) → ℝ))
      ([i < n - l ⊓ n + 1] ((A[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i))[i:i + l ⊓ n] : Fin (l ⊓ n) → ℝ)) :
      ℝ ^ [n, l ⊓ n]) - (([i < n] A[i, (i + 1 - l ⊓ n : ℕ): n ⊓ (i + 1)].exp.sum.log : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑(Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(Fin.LtVal i))[(l ⊓ n - i - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (i + 1) → ℝ).exp ++ (0 : Fin (n - i - 1) → ℝ) : Fin n → ℝ))
      ([i < n - l ⊓ n + 1]
        ((0 : Fin i → ℝ) ++ (z[i + l ⊓ n - 1]'(Fin.LtSubAddVal_Min i) : Fin (l ⊓ n) → ℝ).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) := by
-- proof
  intro hFrows hFn hFpref hFpad hFrow hFwin hFden hFslice hFleft hFright z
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
  have sub_get (M : ℝ ^ [n, l ⊓ n]) (v : Fin n → Fin 1 → ℝ) (r : Fin n) (c : Fin (l ⊓ n)) :
    (M - v) r c = M r c - v r 0 := rfl
  have htr (v : Fin n → ℝ) (r : Fin n) : (((v : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r 0 = v r := rfl
  have hz (r : Fin n) (c : Fin (l ⊓ n)) :
    z r c =
      (if hr : r.val < l ⊓ n - 1 then
        if c.val < l ⊓ n - r.val - 1 then 0
        else A r ⟨c.val - (l ⊓ n - r.val - 1), by have := c.isLt; have := hL; omega⟩
      else
        A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩) - A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum.log := by
    unfold z
    rw [sub_get _ _ r c, htr _ r, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    congr 1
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
      | (
        have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [getSliceFin_congr hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        simp only [Nat.zero_add])
      | (
        have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [hs, LengthSlice.eq.SubMin]
        omega)
      | (
        have hs : (⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
            ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [getSliceFin_congr hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        have hrow : (⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩ : Fin n) = r := by
          apply Fin.ext
          simp
          have := NeZero.pos l
          have := hL
          omega
        rw [hrow]
        congr 1
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        omega)
      | (
        have hs : (⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
            ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [hs, LengthSlice.eq.SubMin]
        have := r.isLt
        have := hL
        omega)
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
    have div_get (M : ℝ ^ [n, l ⊓ n]) (v : Fin n → ℝ) :
      (M / (v : Fin 1 → Fin n → ℝ)ᵀ) r c = M r c / v r := rfl
    unfold zD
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
      rw [getSliceFin_congr hs]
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
        rw [getSliceFin_congr hs]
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
    Real.exp (z r c) = zD r c := by
    rw [hz, hzD]
    have hp := hpos r
    rw [Real.exp_sub, Real.exp_log hp]
    split_ifs with hr hpads
    ·
      obtain hr' | hc' := hc
      · omega
      · omega
    · rfl
    · rfl
  convert tf (l := l) (n := n) A
  ·
    next x =>
    funext c
    have hx : (x : ℕ) < l ⊓ n - 1 := x.isLt
    have hr : (x : ℕ) < n := (hFn x).out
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
    have hvalidc : l ⊓ n - 1 ≤ r.val ∨ l ⊓ n - r.val - 1 ≤ col.val :=
      Or.inr (Nat.le_add_right _ _)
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
    have hx : (x : ℕ) < n - l ⊓ n + 1 := x.isLt
    have hr : x.val + l ⊓ n - 1 < n := (hFrow x).out
    let r : Fin n := ⟨x.val + l ⊓ n - 1, hr⟩
    have hget : z[↑x + l ⊓ n - 1] c = z r c := by
      simp only [GetElem.getElem]
      congr 1
    have hgetD : zD[↑x + l ⊓ n - 1] c = zD r c := by
      simp only [GetElem.getElem]
      congr 1
    have hrval : (r : ℕ) = x.val + l ⊓ n - 1 := rfl
    have hrle : l ⊓ n - 1 ≤ r.val := by
      rw [hrval]
      have := NeZero.pos l
      have := hL
      omega
    have hvalidc : l ⊓ n - 1 ≤ r.val ∨ l ⊓ n - r.val - 1 ≤ c.val :=
      Or.inl hrle
    simp only [Function.exp, Exp.exp]
    change Real.exp (z[↑x + l ⊓ n - 1] c) = zD[↑x + l ⊓ n - 1] c
    rw [hget, hvalid r c hvalidc, ← hgetD]

set_option maxHeartbeats 950000


private lemma torch_getSliceFin_congr {m : ℕ} {s t : Slice}
-- given
  (h : s = t) (x : Fin m → ℝ) (j : Fin (s.length m)) :
-- imply
  x.getSliceFin s j = x.getSliceFin t ⟨j.val, by simpa only [← h] using j.isLt⟩ := by
-- proof
  subst h
  rfl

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
  have : ∀ i : Fin n, Fact (Slice.length ⟨relu ((i : ℤ) + 1 - l), ((i : ℤ) + 1), 1⟩ n =
      i + 1 - (i + 1 - l ⊓ n)) := by
    intro i
    refine ⟨?_⟩
    have hstart : relu ((i : ℤ) + 1 - l) = ((i.val + 1 - l ⊓ n : ℕ) : ℤ) := by
      unfold relu
      have := i.isLt
      have := inf_le_right (a := l) (b := n)
      have := NeZero.pos l
      have := NeZero.pos n
      omega
    have hs : (⟨relu ((i : ℤ) + 1 - l), ((i : ℤ) + 1), 1⟩ : Slice) =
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
      ℝ ^ [n, l ⊓ n]) / (([i < n] A[i, relu ((i : ℤ) + 1 - l):(i : ℤ) + 1].exp.sum : Fin n → ℝ) :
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
  have hstart (r : Fin n) : relu ((r : ℤ) + 1 - l) = ((r.val + 1 - l ⊓ n : ℕ) : ℤ) := by
    unfold relu
    have := r.isLt
    have := NeZero.pos l
    have := hL
    have := NeZero.pos n
    omega
  have hstop (r : Fin n) : (n : ℤ) ⊓ ((r : ℤ) + 1) = ((r + 1 : ℕ) : ℤ) := by
    have hmin : n ⊓ (r + 1) = r + 1 := Nat.min_eq_right (by have := r.isLt; omega)
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_min, hmin]
  have hden (r : Fin n) :
    A[r, relu ((r : ℤ) + 1 - l):(r : ℤ) + 1].exp.sum =
      A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum := by
    have hs : (⟨relu ((r : ℤ) + 1 - l), (r : ℤ) + 1, 1⟩ : Slice) =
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
        Real.exp (A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩)) / A[r, relu ((r : ℤ) + 1 - l):(r : ℤ) + 1].exp.sum := by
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
        rw [torch_getSliceFin_congr hs]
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
      rw [torch_getSliceFin_congr hs]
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
  have : Fact (l ⊓ n - 1 + (n - l ⊓ n + 1) = n) := ⟨by have := NeZero.pos l; have := NeZero.pos n; have := hL; omega⟩
  have : ∀ t : Fin (l ⊓ n - 1), Fact ((t : ℕ) < n) := fun t => ⟨Fin.LtVal t⟩
  have hTpref : ∀ t : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((t : ℕ) : ℤ) + 1, 1⟩ n = t + 1) := by
    intro t
    refine ⟨?_⟩
    have hs : (⟨((0 : ℕ) : ℤ), ((t : ℕ) : ℤ) + 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := t.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    have := hL
    omega
  have : ∀ t : Fin (l ⊓ n - 1), Fact (l ⊓ n - t - 1 + (t + 1) = l ⊓ n) := fun t => ⟨by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; omega⟩
  have : ∀ t : Fin (n - l ⊓ n + 1), Fact ((t : ℕ) + l ⊓ n - 1 < n) := fun t => ⟨Fin.LtSubAddVal_Min t⟩
  have hTwin : ∀ t : Fin (n - l ⊓ n + 1), Fact (Slice.length ⟨((t : ℕ) : ℤ), ((t : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro t
    refine ⟨?_⟩
    have hs : (⟨((t : ℕ) : ℤ), ((t : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((t : ℕ) : ℤ), (((t : ℕ) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
      congr 1
    rw [hs, LengthSlice.eq.SubMin]
    have := NeZero.pos l
    have := NeZero.pos n
    have := hL
    have := t.isLt
    omega
  have : ∀ t : Fin n, Fact (Slice.length ⟨((t + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((t : ℤ) + 1), 1⟩ n =
      t + 1 - (t + 1 - l ⊓ n)) := by
    intro t
    refine ⟨?_⟩
    have hs : (⟨((t + 1 - l ⊓ n : ℕ) : ℤ), (n : ℤ) ⊓ ((t : ℤ) + 1), 1⟩ : Slice) =
        ⟨((t + 1 - l ⊓ n : ℕ) : ℤ), ((t + 1 : ℕ) : ℤ), 1⟩ := by
      rw [hstop]
    rw [hs, LengthSlice.eq.SubMin]
    have := t.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have hTslice : ∀ t : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - t - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ (l ⊓ n) = t + 1) := by
    intro t
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    have := t.isLt
    have := NeZero.pos l
    have := NeZero.pos n
    omega
  have : ∀ t : Fin (l ⊓ n - 1), Fact ((t : ℕ) + 1 + (n - t - 1) = n) := fun t => ⟨by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; have := hL; omega⟩
  have : ∀ t : Fin (n - l ⊓ n + 1), Fact ((t : ℕ) + l ⊓ n + (n - t - l ⊓ n) = n) := fun t => ⟨by have := t.isLt; have := NeZero.pos l; have := NeZero.pos n; have := hL; omega⟩
  let zT : ℝ ^ [n, l ⊓ n] :=
    (Matrix.vstack
      ([t < l ⊓ n - 1] ((0 : Fin (l ⊓ n - t - 1) → ℝ) ++ ((A[t]'(Fin.LtVal t))[:t + 1].exp : Fin (t + 1) → ℝ) : Fin (l ⊓ n) → ℝ))
      ([t < n - l ⊓ n + 1] ((A[t + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t))[t:t + l ⊓ n].exp : Fin (l ⊓ n) → ℝ)) :
      ℝ ^ [n, l ⊓ n]) / (([t < n] A[t, (t + 1 - l ⊓ n : ℕ): n ⊓ (t + 1)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  have hzT (r : Fin n) (c : Fin (l ⊓ n)) :
    zT r c =
      (if hr : r.val < l ⊓ n - 1 then
        if c.val < l ⊓ n - r.val - 1 then 0
        else Real.exp (A r ⟨c.val - (l ⊓ n - r.val - 1), by have := c.isLt; have := hL; omega⟩)
      else
        Real.exp (A r ⟨r.val + 1 - l ⊓ n + c.val, by have := c.isLt; have := r.isLt; have := hL; omega⟩)) / A[r, (r + 1 - l ⊓ n : ℕ): n ⊓ (r + 1)].exp.sum := by
    have hrowsT : l ⊓ n - 1 + (n - l ⊓ n + 1) = n := by
      have := NeZero.pos l
      have := hL
      have := NeZero.pos n
      omega
    unfold zT
    rw [div_get, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsT]
    congr 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hr : r.val < l ⊓ n - 1 then
      rw [dite_eq_left hr, dite_eq_left hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hp : c.val < l ⊓ n - r.val - 1 then
        rw [dite_eq_left (by simpa using hp), ite_eq_left hp]
        simp
      else
        rw [dite_eq_right (by simpa using hp), ite_eq_right hp]
        erw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast, Function.exp, Exp.exp]
        have hs : (⟨(0 : ℤ), ((r : ℕ) : ℤ) + 1, 1⟩ : Slice) =
            ⟨((0 : ℕ) : ℤ), ((r.val + 1 : ℕ) : ℤ), 1⟩ := by
          congr 1
        rw [torch_getSliceFin_congr hs]
        rw [Vector.GetGet_Slice.eq.Get_Add.fun]
        simp only [Nat.zero_add]
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        simp
        omega
        all_goals try exact (hTpref ⟨r.val, hr⟩).out
    else
      rw [dite_eq_right hr, dite_eq_right hr]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast, Function.exp, Exp.exp]
      have hs : (⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) : ℕ) : ℤ) + l ⊓ n, 1⟩ : Slice) =
          ⟨((r.val - (l ⊓ n - 1) : ℕ) : ℤ), ((r.val - (l ⊓ n - 1) + l ⊓ n : ℕ) : ℤ), 1⟩ := by
        congr 1
      rw [torch_getSliceFin_congr hs]
      rw [Vector.GetGet_Slice.eq.Get_Add.fun]
      have hrow : (⟨r.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := r.isLt; have := hL; omega⟩ : Fin n) = r := by
        apply Fin.ext
        simp
        have := NeZero.pos l
        have := hL
        omega
      simp only [GetElem.getElem]
      rw [hrow]
      apply congrArg Real.exp
      apply congrArg A[r]
      apply Fin.ext
      simp
      have := NeZero.pos l
      have := hL
      omega
      all_goals try exact (hTwin ⟨r.val - (l ⊓ n - 1), by have := r.isLt; have := Nat.le_of_not_gt hr; omega⟩).out
  have hpack (r : Fin n) (c : Fin (l ⊓ n)) : z r c = zT r c := by
    rw [hz, hzT, hden]
    if hr : r.val < l ⊓ n - 1 then
      have hrL : r.val < l ⊓ n := by
        have := NeZero.pos l
        have := NeZero.pos n
        omega
      simp only [hr, hrL, ↓reduceDIte]
      if hp : c.val < l ⊓ n - 1 - r.val then
        have hpT : c.val < l ⊓ n - r.val - 1 := by omega
        simp only [hp, hpT, ↓reduceIte]
      else
        have hpT : ¬ c.val < l ⊓ n - r.val - 1 := by omega
        simp only [hp, hpT, ↓reduceIte]
        apply congrArg (fun x => x / _)
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        simp
        omega
    else
      have hrn : ¬ r.val < l ⊓ n - 1 := hr
      simp only [hrn, ↓reduceDIte]
      if hrL : r.val < l ⊓ n then
        have hrEq : r.val = l ⊓ n - 1 := by omega
        simp only [hrL, ↓reduceDIte]
        have hpad : l ⊓ n - 1 - r.val = 0 := by omega
        have hp : ¬ c.val < l ⊓ n - 1 - r.val := by omega
        simp only [hp, ↓reduceIte]
        apply congrArg (fun x => x / _)
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        simp
        have : r.val + 1 - l ⊓ n = 0 := by omega
        omega
      else
        simp only [hrL, ↓reduceDIte]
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
        rw [torch_getSliceFin_congr hs]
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
  have hscatT_bound
    (hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1)) :
    l ⊓ n + j.val - i - 1 < l ⊓ n :=
    hscat_bound hj
  have hscatT :
    (Matrix.vstack
      ([t < l ⊓ n - 1]
        (((zT[t]'(Fin.LtVal t))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ) ++ (0 : Fin (n - t - 1) → ℝ) : Fin n → ℝ))
      ([t < n - l ⊓ n + 1]
        ((0 : Fin t → ℝ) ++ (zT[t + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - t - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) i j =
      if hj : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) then
        zT i ⟨l ⊓ n + j.val - i - 1, hscatT_bound hj⟩
      else
        0 := by
    have hrowsT : l ⊓ n - 1 + (n - l ⊓ n + 1) = n := by
      have := NeZero.pos l
      have := hL
      have := NeZero.pos n
      omega
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrowsT]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    if hi : i.val < l ⊓ n - 1 then
      rw [dite_eq_left hi]
      rw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hjL : j.val < i.val + 1 then
        rw [dite_eq_left (by omega)]
        rw [Vector.GetCast.eq.Get.of.Eq.fun]
        simp only [Fin.cast]
        have hs : (⟨((l ⊓ n - i.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ : Slice) =
            ⟨((l ⊓ n - i.val - 1 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ), 1⟩ := rfl
        rw [torch_getSliceFin_congr hs]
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
        exact (hTslice ⟨i.val, hi⟩).out
      else
        rw [dite_eq_right (by omega)]
        have hmem : ¬ (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + 1) := by
          simp only [Set.mem_Ioo]
          omega
        rw [dite_eq_right hmem]
        simp
      all_goals try omega
    else
      rw [dite_eq_right hi]
      erw [Vector.GetCast.eq.Get.of.Eq.fun]
      simp only [Fin.cast]
      rw [Vector.GetAppend.eq.Ite_Get.fun]
      if hjL : j.val < i.val + 1 then
        rw [dite_eq_left (by dsimp; have := Nat.le_of_not_gt hi; have := NeZero.pos l; have := hL; omega)]
        rw [Vector.GetAppend.eq.Ite_Get.fun]
        simp only [Fin.cast]
        if hj0 : j.val < i.val - (l ⊓ n - 1) then
          rw [dite_eq_left (by simpa using hj0)]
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
          have hrow : (⟨i.val - (l ⊓ n - 1) + l ⊓ n - 1, by have := i.isLt; have := hL; omega⟩ : Fin n) = i := by
            apply Fin.ext
            simp
            have := NeZero.pos l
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
      all_goals try omega
  have hTF := tf (l := l) (n := n) A
  refine (hTF i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  change
    (Matrix.vstack
      ([t < l ⊓ n - 1]
        (((zT[t]'(Fin.LtVal t))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ) ++ (0 : Fin (n - t - 1) → ℝ) : Fin n → ℝ))
      ([t < n - l ⊓ n + 1]
        ((0 : Fin t → ℝ) ++ (zT[t + l ⊓ n - 1]'(Fin.LtSubAddVal_Min t) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - t - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) i j =
    (Matrix.vstack
      ([t < l ⊓ n]
        (((z[t]'(by have := t.isLt; have := hL; omega))[(l ⊓ n - t - 1 : ℕ):(l ⊓ n : ℕ)] : Fin (t + 1) → ℝ) ++ (0 : Fin (n - 1 - t) → ℝ) : Fin n → ℝ))
      ([t < n - l ⊓ n]
        ((0 : Fin (t + 1) → ℝ) ++ (z[t + l ⊓ n]'(by have := t.isLt; omega) : Fin (l ⊓ n) → ℝ) ++ (0 : Fin (n - 1 - t - l ⊓ n) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) i j
  rw [hscatT, hscat]
  split_ifs with hj
  ·
    exact (hpack i ⟨_, hscat_bound hj⟩).symm
  ·
    rfl


-- created on 2021-12-29
-- updated on 2026-12-20
