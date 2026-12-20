import Lemma.Matrix.XEqSoftmaxAddAdd_SMul_1Mul_InftyAddVstackSStack_Append_0Stack_Append
import Lemma.Vector.GetCast.eq.Get.of.Eq
open Matrix Hyperreal List Vector Fin Set
open scoped Matrix Transpose


private lemma row_slice
  {n d : ℕ}
-- given
  (Q K : ℝ ^ [n, d])
  (W : ℝ ^ [d, d])
  (r : Fin n)
  (s : Slice) :
-- imply
  Q[r] ᵥ* W ᵥ* ((K : Fin n → Fin d → ℝ).getSliceFin s)ᵀ =
    (Q * W * Kᵀ)[r].getSliceFin s := by
-- proof
  funext j
  dsimp [GetElem.getElem, Function.getSliceFin, Matrix.vecMul, dotProduct]
  have ht (a : Fin d) :
    (((K : Fin n → Fin d → ℝ).getSliceFin s)ᵀ) a j =
    ((K : Fin n → Fin d → ℝ).getSliceFin s) j a :=
    rfl
  conv_lhs =>
    arg 2
    intro i_1
    arg 2
    rw [ht]
  dsimp [Function.getSliceFin]
  erw [Matrix.mul_apply_eq_vecMul]
  dsimp [Matrix.vecMul, dotProduct]
  conv_rhs =>
    arg 2
    intro i_1
    arg 1
    erw [Matrix.mul_apply]
  have hKt (a : Fin d) (b : Fin n) : Kᵀ a b = K b a := rfl
  conv_rhs =>
    arg 2
    intro i_1
    arg 2
    rw [hKt]

private lemma row_slice_cast
  {n d m : ℕ}
  {s : Slice}
-- given
  (Q K : ℝ ^ [n, d])
  (W : ℝ ^ [d, d])
  (r : Fin n)
  (h : Fact (s.length n = m)) :
-- imply
  (Q[r] ᵥ* W ᵥ* ((K : Fin n → Fin d → ℝ).getSliceFin s : Fin m → Fin d → ℝ)ᵀ : Fin m → ℝ) =
    (cast (congrArg (fun k => Fin k → ℝ) (h.out : s.length n = m))
      ((Q * W * Kᵀ)[r].getSliceFin s)) := by
-- proof
  funext j
  dsimp [GetElem.getElem]
  have hlen : s.length n = m := h.out
  rw [GetCast.eq.Get.of.Eq.fun hlen]
  dsimp [Function.getSliceFin, Matrix.vecMul, dotProduct]
  have ht (a : Fin d) :
    ((cast (congrArg (fun k => Fin k → Fin d → ℝ) hlen)
      ((K : Fin n → Fin d → ℝ).getSliceFin s))ᵀ) a j =
    (cast (congrArg (fun k => Fin k → Fin d → ℝ) hlen)
      ((K : Fin n → Fin d → ℝ).getSliceFin s)) j a :=
    rfl
  conv_lhs =>
    arg 2
    intro i_1
    arg 2
    rw [ht]
  conv_lhs =>
    arg 2
    intro i_1
    arg 2
    rw [GetCast.eq.Get.of.Eq.fun hlen]
  dsimp [Function.getSliceFin]
  erw [Matrix.mul_apply_eq_vecMul]
  dsimp [Matrix.vecMul, dotProduct]
  conv_rhs =>
    arg 2
    intro i_1
    arg 1
    erw [Matrix.mul_apply]
  have hKt (a : Fin d) (b : Fin n) : Kᵀ a b = K b a := rfl
  conv_rhs =>
    arg 2
    intro i_1
    arg 2
    rw [hKt]

/--
Log-sum-exp form of the biased bilinear-attention band-masked softmax in
TensorFlow block layout, matching the general matrix reassembly.
The bilinear scores follow Dozat and Manning,
[Deep Biaffine Attention for Neural Dependency Parsing](https://arxiv.org/abs/1611.01734).
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
  {d : ℕ}
-- given
  (Q K : ℝ ^ [n, d])
  (W : ℝ ^ [d, d])
  (H : Fin n → ℝ) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (n - u ⊓ n + u ⊓ n = n) := ⟨Nat.sub_add_cancel inf_le_right⟩
  have : Fact (l ⊓ n - 1 + u ⊓ n = l ⊓ n + u ⊓ n - 1) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · rw [inf_eq_right.mpr (Nat.zero_le l), inf_eq_right.mpr (Nat.zero_le u)]
    · exact (Nat.sub_add_comm (le_inf (Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)) hn)).symm
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n = i) := by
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
  have : ∀ i : Fin (n - l ⊓ n),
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
  have : ∀ i : Fin (n - u ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩ n = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hu := inf_le_right (a := u) (b := n)
    rw [← Nat.cast_add, LengthSlice.eq.SubMin]
    have hin : (i : ℕ) + u ⊓ n ≤ n := by omega
    simp only [Nat.min_eq_left hin]
    omega
  have : ∀ i : Fin (u ⊓ n),
      Fact (Slice.length ⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = u ⊓ n - i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hun := inf_le_right (a := u) (b := n)
    have hs : (⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
        ⟨((i + n - u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
      congr 1
      omega
    rw [hs]
    simp only [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (u ⊓ n), Fact (u ⊓ n - (i : ℕ) + (i : ℕ) = u ⊓ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [Nat.sub_add_cancel]
    omega
  have : Fact (l ⊓ n - 1 + (n - (l ⊓ n - 1)) = n) := by
    refine ⟨?_⟩
    have := inf_le_right (a := l) (b := n)
    omega
  have : Fact (n - (u ⊓ n - 1) + (u ⊓ n - 1) = n) := by
    refine ⟨?_⟩
    have := inf_le_right (a := u) (b := n)
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - i - 1 : ℕ) : ℤ),
      (l ⊓ n - 1 : ℕ), 1⟩ (l ⊓ n + u ⊓ n - 1) = i) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    rw [LengthSlice.eq.SubMin]
    omega
  have : Fact (Slice.length ⟨((0 : ℕ) : ℤ), (l ⊓ n - 1 : ℕ), 1⟩
      (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      simp only [LengthSlice.eq.SubMin]
      omega
  have : Fact (Slice.length ⟨(l ⊓ n - 1 : ℕ),
      ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩
      (l ⊓ n + u ⊓ n - 1) = u ⊓ n) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      rw [LengthSlice.eq.SubMin]
      omega
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨(l ⊓ n - 1 : ℕ),
      ((l ⊓ n + u ⊓ n - 1 - i - 1 : ℕ) : ℤ), 1⟩
      (l ⊓ n + u ⊓ n - 1) = u ⊓ n - 1 - i) := by
    intro i
    refine ⟨?_⟩
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have := inf_le_right (a := u) (b := n)
    simp only [LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin (l ⊓ n - 1), Fact (i + (n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - (l ⊓ n - 1)),
      Fact (i + (l ⊓ n - 1) + (n - i - (l ⊓ n - 1)) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := l) (b := n)
    omega
  have : ∀ i : Fin (n - (u ⊓ n - 1)),
      Fact (i + u ⊓ n + (n - i - u ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hu1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
    have := inf_le_right (a := u) (b := n)
    omega
  have : ∀ i : Fin (u ⊓ n - 1),
      Fact (n - u ⊓ n + i + 1 + (u ⊓ n - 1 - i) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  have : Fact (l ⊓ n - 1 + 1 + (u ⊓ n - 1) = l ⊓ n + u ⊓ n - 1) := ⟨by have := NeZero.pos l; have := NeZero.pos u; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin n,
      Fact (Slice.length ⟨relu ((i : ℤ) + 1 - l), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
        (i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1)) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := NeZero.pos l
    have hu := NeZero.pos u
    have hstart : relu ((i : ℤ) + 1 - l) = ((i.val + 1 - l : ℕ) : ℤ) := by
      unfold relu
      omega
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin n,
      Fact ((i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1) =
        Slice.length ⟨relu ((i : ℤ) + 1 - l), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := NeZero.pos l
    have hu := NeZero.pos u
    have hstart : relu ((i : ℤ) + 1 - l) = ((i.val + 1 - l : ℕ) : ℤ) := by
      unfold relu
      omega
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    omega
  let z : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (Q[i] ᵥ* W ᵥ* (K[:i] : Fin i → Fin d → ℝ)ᵀ : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (Q[i + l ⊓ n] ᵥ* W ᵥ* (K[i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → Fin d → ℝ)ᵀ : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (Q[i] ᵥ* W ᵥ* (K[i:i + u ⊓ n] : Fin (u ⊓ n) → Fin d → ℝ)ᵀ : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((Q[i + n - u ⊓ n] ᵥ* W ᵥ* (K[i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → Fin d → ℝ)ᵀ : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) + (Matrix.hstack (Matrix.hstack (0 : ℝ ^ [n, l ⊓ n - 1]) ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ ^ [n, 1])) (0 : ℝ ^ [n, u ⊓ n - 1]) : ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) - (([i < n]
        ((Q[i] ᵥ* W ᵥ* K[relu ((i : ℤ) + 1 - l):(n : ℤ) ⊓ ((i : ℤ) + u)]ᵀ + ((0 : Fin ((i : ℕ) ⊓ (l - 1)) → ℝ) ++ H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  (((Q * W * Kᵀ + H • 1 : ℝ ^ [n, n]) : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((z[i + l ⊓ n - 1]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ).exp ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) + (Matrix.vstack
        ([i < n - (u ⊓ n - 1)]
          ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ).exp ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([i < u ⊓ n - 1]
          ((0 : Fin (n - u ⊓ n + i + 1) → ℝ) ++ ((z[n - u ⊓ n + i + 1]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - i - 1 : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ).exp : Fin n → ℝ)) :
        ℝ ^ [n, n])) := by
-- proof
  iterate 22 intro
  have hpref (i : Fin (l ⊓ n)) :
    (Q[i] ᵥ* W ᵥ* (K[:i] : Fin i → Fin d → ℝ)ᵀ : Fin i → ℝ) =
      ((Q * W * Kᵀ)[i, :i] : Fin i → ℝ) :=
    row_slice_cast (m := (i : ℕ)) (s := ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩) Q K W
      ⟨i, Nat.lt_of_lt_of_le i.isLt inf_le_right⟩ inferInstance
  have hlow (i : Fin (n - l ⊓ n)) :
    (Q[i + l ⊓ n] ᵥ* W ᵥ* (K[i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → Fin d → ℝ)ᵀ :
        Fin (l ⊓ n - 1) → ℝ) =
      ((Q * W * Kᵀ)[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) :=
    row_slice_cast (m := l ⊓ n - 1)
      (s := ⟨((i : ℕ) : ℤ) + 1, ((i : ℕ) : ℤ) + ((l ⊓ n : ℕ) : ℤ), 1⟩) Q K W
      ⟨(i : ℕ) + l ⊓ n, by have := i.isLt; have := inf_le_right (a := l) (b := n); omega⟩
      inferInstance
  have hupp (i : Fin (n - u ⊓ n)) :
    (Q[i] ᵥ* W ᵥ* (K[i:i + u ⊓ n] : Fin (u ⊓ n) → Fin d → ℝ)ᵀ : Fin (u ⊓ n) → ℝ) =
      ((Q * W * Kᵀ)[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) :=
    row_slice_cast (m := u ⊓ n) (s := ⟨((i : ℕ) : ℤ), ((i : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ), 1⟩) Q K W
      ⟨i, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le n (u ⊓ n))⟩ inferInstance
  have hlast (i : Fin (u ⊓ n)) :
    (Q[i + n - u ⊓ n] ᵥ* W ᵥ* (K[i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → Fin d → ℝ)ᵀ :
        Fin (u ⊓ n - i) → ℝ) =
      ((Q * W * Kᵀ)[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) :=
    row_slice_cast (m := u ⊓ n - i)
      (s := ⟨((i : ℕ) : ℤ) + ((n : ℕ) : ℤ) - ((u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩) Q K W
      ⟨(i : ℕ) + n - u ⊓ n, by have := i.isLt; have := inf_le_right (a := u) (b := n); have := NeZero.pos n; omega⟩
      inferInstance
  have hwin (i : Fin n) :
    Q[i] ᵥ* W ᵥ* K[relu ((i : ℤ) + 1 - l):(n : ℤ) ⊓ ((i : ℤ) + u)]ᵀ =
      (Q * W * Kᵀ)[i, relu ((i : ℤ) + 1 - l):(n : ℤ) ⊓ ((i : ℤ) + u)] :=
    row_slice Q K W i ⟨relu ((i : ℤ) + 1 - l), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩
  dsimp only
  simp_rw [hpref, hlow, hupp, hlast, hwin]
  exact XEqSoftmaxAddAdd_SMul_1Mul_InftyAddVstackSStack_Append_0Stack_Append (A := Q * W * Kᵀ) (H := H)


-- created on 2022-01-05
-- updated on 2026-12-20
