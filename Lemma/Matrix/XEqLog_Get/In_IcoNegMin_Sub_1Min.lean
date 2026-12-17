import Def.Data.Tensor.Defs.Part4
import Def.Type.Type
import Def.Tensor.Tensor
import Instance.Coe.Int.Nat
import Instance.HSub.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Lemma.Hyperreal.XEqCoeLog.of.XEqCoe.Ne_0
import Lemma.Matrix.BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyDivBandPartExp
open Matrix Hyperreal List
open scoped Matrix Transpose


private lemma window_sum_pos
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n])
  (i : Fin n) :
-- imply
  0 < (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum := by
-- proof
  rw [Function.sum, finsum_eq_sum_of_fintype]
  refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
  rw [Finset.univ_nonempty_iff]
  refine ⟨⟨0, ?_⟩⟩
  have hs : (⟨relu ((i : ℤ) + 1 - (l : ℤ)), (n : ℤ) ⊓ ((i : ℤ) + (u : ℤ)), 1⟩ : Slice) =
      ⟨((i.val + 1 - l : ℕ) : ℤ), ((n ⊓ (i.val + u) : ℕ) : ℤ), 1⟩ := by
    unfold relu
    rw [Nat.cast_min, Nat.cast_add]
    grind
  rw [hs, LengthSlice.eq.SubMin]
  simp
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hi := i.isLt
  omega

private lemma band_keep
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
  {i j : Fin n}
-- given
  (A : ℝ ^ [n, n])
  (h : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ))) :
-- imply
  (A.band_part (l - 1) (u - 1)) i j = A i j := by
-- proof
  simp only [Matrix.band_part, Matrix.of_apply, Set.mem_Ioo, Nat.cast_one] at h ⊢
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  rw [(by omega : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1),
    (by omega : ((u - 1 : ℕ) : ℤ) = (u : ℤ) - 1)]
  rw [ite_eq_left ⟨by omega, by omega, one_dvd _⟩]

/-- Log of one in-window entry of the block softmax.

`z` is the band-masked softmax and `z'` is the compact log-domain block of the [log-sum-exp form](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.logsumexp). Off-window pads are `0`. At the given row `i`, the offset `h[i]` reads column `i + h[i]` of `z` and column `h[i] + l ⊓ n - 1` of `z'`. -/

@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
  {i : Fin n}
-- given
  (A : ℝ ^ [n, n])
  (h : Fin n → ℤ)
  (h₀ : h[i] ∈ Set.Ico (-(i ⊓ (l - 1) : ℤ)) (((n - i) ⊓ u : ℕ) : ℤ)) :
-- imply
  let z : ℝ* ^ [n, n] :=
    ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax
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
  let z' : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) - (([i < n]
        (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  have : (((i : ℤ) + h[i] : ℤ) : ℕ) < n := by
    rw [Set.mem_Ico] at h₀
    have h₁ := i.isLt
    rw [Int.toNat_lt (by omega)]
    omega
  have : ((h[i] + (l ⊓ n : ℤ) - 1 : ℤ) : ℕ) < l ⊓ n + u ⊓ n - 1 := by
    rw [Set.mem_Ico] at h₀
    have h₁ := i.isLt
    have hl := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    rw [Int.toNat_lt (by omega)]
    omega
  Log.log z[i][(((i : ℤ) + h[i] : ℤ) : ℕ)] ≈
    ↑z'[i][((h[i] + (l ⊓ n : ℤ) - 1 : ℤ) : ℕ)] := by
-- proof
  intro z _ _ _ _ _ _ _ _ _ z' hj hq
  let j : Fin n := ⟨(((i : ℤ) + h[i] : ℤ) : ℕ), hj⟩
  let q : Fin (l ⊓ n + u ⊓ n - 1) := ⟨((h[i] + (l ⊓ n : ℤ) - 1 : ℤ) : ℕ), hq⟩
  change Log.log (z i j) ≈ ↑(z' i q)
  have h₁ := i.isLt
  rw [Set.mem_Ico] at h₀
  have hjz : (j.val : ℤ) = (i.val : ℤ) + h[i] := by
    dsimp only [j]
    rw [Int.toNat_of_nonneg (by grind)]
  have h₂ : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)) := by
    rw [Set.mem_Ioo, hjz]
    grind
  have hslice : (A[i][((i : ℕ) - (l - 1) : ℕ):(n ⊓ ((i : ℕ) + (u - 1) + 1) : ℕ)].exp).sum =
      (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum := by
    exact congrArg (fun s : Slice => (Function.exp (Function.getSliceFin A[i] s)).sum) <| by
      have hstart : (((i : ℕ) - (l - 1) : ℕ) : ℤ) = relu ((i : ℤ) + 1 - (l : ℤ)) := by
        unfold relu
        have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
        rw [(by omega : (i : ℕ) - (l - 1) = i.val + 1 - l)]
        obtain h | h := le_total (i.val + 1) l
        ·
          rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
          apply Eq.symm
          apply max_eq_right
          omega
        ·
          have hnat : ((i.val + 1 - l : ℕ) : ℤ) = (i : ℤ) + 1 - (l : ℤ) := by
            rw [Nat.cast_sub h]
            norm_num
          rw [hnat]
          apply Eq.symm
          apply max_eq_left
          omega
      have hstop : ((n ⊓ ((i : ℕ) + (u - 1) + 1) : ℕ) : ℤ) = (n : ℤ) ⊓ ((i : ℤ) + (u : ℤ)) := by
        have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
        rw [(by rw [Nat.add_assoc, Nat.sub_add_cancel hu] : (i : ℕ) + (u - 1) + 1 = i.val + u),
          Nat.cast_min, Nat.cast_add]
      simp [hstart, hstop]
  have hr :
    (((A.exp).band_part (l - 1) (u - 1) / (([t < n]
      (A[t][((t : ℕ) - (l - 1) : ℕ):(n ⊓ ((t : ℕ) + (u - 1) + 1) : ℕ)].exp).sum : Fin n → ℝ) :
      Fin 1 → Fin n → ℝ)ᵀ) i j) =
      Real.exp (A i j - (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum.log) := by
    simp only [HDiv.hDiv, Transpose.transpose, Function.transpose]
    rw [band_keep (l := l) (u := u) A.exp h₂]
    simp only [Matrix.exp, Exp.exp]
    rw [hslice, Real.exp_sub, Real.exp_log (window_sum_pos (l := l) (u := u) A i)]
    simp only [HDiv.hDiv]
  have hlog := XEqCoeLog.of.XEqCoe.Ne_0 (Real.exp_ne_zero _)
    ((XEqSoftmaxAdd_Mul_InftyDivBandPartExp (l := l - 1) (u := u - 1) A i j).trans
      (XEq.of.Eq (congrArg Hyperreal.ofReal hr)))
  have hval : z' i q = A i j - (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum.log := by
    let B : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
      (Matrix.hstack (m := n) (n := l ⊓ n - 1)
        (Matrix.vstack
          ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
          ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ)))
        (Matrix.vstack
          ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ))
          ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
          ℝ ^ [n, u ⊓ n]) :
        ℝ ^ [n, l ⊓ n + u ⊓ n - 1])
    have hz' : z' = B - (([t < n]
        (((A[t, relu (t + 1 - l): n ⊓ (t + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ := rfl
    let I (M : ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) : ℝ ^ [n, n] :=
      [r < n] [c < n]
        if hb : (c : ℤ) ∈ Set.Ioo ((r : ℤ) - (l : ℤ)) ((r : ℤ) + (u : ℤ)) then
          M[r][l ⊓ n + (c : ℕ) - (r : ℕ) - 1]'(by simp only [Set.mem_Ioo] at hb; grind)
        else 0
    have hIB : I B i j = B i q := by
      dsimp only [I]
      simp only [Matrix.of_apply, h₂, dite_true]
      exact congrArg (B i) (Fin.ext <| by
        dsimp only [q]
        have hc : ((h[i] + (l ⊓ n : ℤ) - 1).toNat : ℤ) = h[i] + (l ⊓ n : ℤ) - 1 :=
          Int.toNat_of_nonneg (by grind)
        omega)
    rw [hz']
    simp only [HSub.hSub, Transpose.transpose, Function.transpose]
    have hband : A.band_part (l - 1) (u - 1) = I B := by
      rw [BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append (l := l) (u := u) A]
      dsimp only [I]
      exact AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add (l := l) (u := u) (z := B)
    rw [← hIB, ← congrArg (fun M : ℝ ^ [n, n] => M i j) hband, band_keep (l := l) (u := u) A h₂]
  dsimp only [z]
  simpa [hval, Real.log_exp] using hlog

/-- Log of one in-window entry of the TensorFlow block softmax.

The compact block and the column `h[i] + l ⊓ n - 1` agree with the PyTorch form at the given row. The [TensorFlow reassembly](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.logsumexp_tf) puts the boundary rows in the lower stacks. -/

@[path]
private lemma tf
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
  {i : Fin n}
-- given
  (A : ℝ ^ [n, n])
  (h : Fin n → ℤ)
  (h₀ : h[i] ∈ Set.Ico (-(i ⊓ (l - 1) : ℤ)) (((n - i) ⊓ u : ℕ) : ℤ)) :
-- imply
  let z : ℝ* ^ [n, n] :=
    ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax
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
  let z' : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) - (([i < n]
        (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  have : (((i : ℤ) + h[i] : ℤ) : ℕ) < n := by
    rw [Set.mem_Ico] at h₀
    have h₁ := i.isLt
    rw [Int.toNat_lt (by omega)]
    omega
  have : ((h[i] + (l ⊓ n : ℤ) - 1 : ℤ) : ℕ) < l ⊓ n + u ⊓ n - 1 := by
    rw [Set.mem_Ico] at h₀
    have h₁ := i.isLt
    have hl := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    rw [Int.toNat_lt (by omega)]
    omega
  Log.log z[i][(((i : ℤ) + h[i] : ℤ) : ℕ)] ≈
    ↑z'[i][((h[i] + (l ⊓ n : ℤ) - 1 : ℤ) : ℕ)] :=
-- proof
  main A h h₀


-- created on 2022-01-05
-- updated on 2026-12-17
