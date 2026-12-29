import Instance.Coe.FunctionFin.FunctionFin
import Instance.Coe.Int.Nat
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Lemma.Matrix.Eq_Add_Ite_Get
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append
open Matrix Hyperreal List Vector Fin Set Nat Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append
open scoped Matrix Transpose
set_option maxHeartbeats 950000


private lemma get_slice {n : ℕ} {a b : ℤ}
-- given
  (x : Fin n → α)
  (j : Fin (Slice.length ⟨a, b, 1⟩ n))
  (h_a : a ≥ 0) (h_b : b ≥ 0) :
-- imply
  x.getSliceFin ⟨a, b, 1⟩ j = x ⟨a.toNat + j.val, by have hj := j.isLt; lift a to ℕ using h_a; lift b to ℕ using h_b; simp only [LengthSlice.eq.SubMin] at hj; omega⟩ := by
-- proof
  lift a to ℕ using h_a
  lift b to ℕ using h_b
  exact GetGet_Slice.eq.Get_Add.fun x j

private lemma window_log
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
-- given
  (A : ℝ ^ (n × n))
  (H : Fin n → ℝ)
  (i : Fin n) :
-- imply
  have : Fact (Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
      (i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1)) := by
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := NeZero.pos l
    have hu := NeZero.pos u
    have hstart : ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
      omega
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    omega
  have : Fact ((i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1) =
      Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) := by
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := NeZero.pos l
    have hu := NeZero.pos u
    have hstart : ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
      omega
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    omega
  (A[i, ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + u)] + ((0 : Fin ((i : ℕ) ⊓ (l - 1)) → ℝ) ++ H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log =
    (A[i, (i + 1 - l : ℕ): n ⊓ (i + u)] + fun j : Fin _ => if (j : ℕ) = (i : ℕ) ⊓ (l - 1) then H[i] else 0).exp.sum.log := by
-- proof
  intros
  have hi := i.isLt
  have hl := NeZero.pos l
  have hu := NeZero.pos u
  have hstart : ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
    omega
  have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ ((i : ℕ) + u) : ℕ) : ℤ) := by
    rw [Nat.cast_min, Nat.cast_add]
  have hlen :
    Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
      Slice.length ⟨((i + 1 - l : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n := by
    rw [hstart]
  have hlen_sub :
    Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
      n ⊓ ((i : ℕ) + u) - (i.val + 1 - l) := by
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    have hle : n ⊓ ((i : ℕ) + u) ≤ n := inf_le_left
    rw [Nat.min_eq_left hle]
  have hblock := (Fact.out : Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
      (i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1))
  have hrelu0 : 0 ≤ ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ) := Nat.cast_nonneg _
  have hstop0 : 0 ≤ (n : ℤ) ⊓ ((i : ℤ) + u) := by omega
  let bias : Fin ((i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1)) → ℝ :=
    (0 : Fin ((i : ℕ) ⊓ (l - 1)) → ℝ) ++ H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ)
  have hbias (k : Fin ((i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1))) :
    bias k = if (k : ℕ) = (i : ℕ) ⊓ (l - 1) then H[i] else 0 := by
    dsimp [bias]
    rw [GetAppend.eq.Ite_Get.fun]
    if hleft : (k : ℕ) < (i : ℕ) ⊓ (l - 1) + 1 then
      rw [dite_eq_left hleft, GetAppend.eq.Ite_Get.fun]
      if h0 : (k : ℕ) < (i : ℕ) ⊓ (l - 1) then
        rw [dite_eq_left h0]
        simp [Nat.ne_of_lt h0]
      else
        rw [dite_eq_right h0]
        have : (k : ℕ) = (i : ℕ) ⊓ (l - 1) := by omega
        simp [this]
    else
      rw [dite_eq_right hleft]
      have : (k : ℕ) ≠ (i : ℕ) ⊓ (l - 1) := by omega
      simp [this]
  rw [Function.sum, Function.sum, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_bij (fun j _ => ⟨j, Nat.lt_of_lt_of_eq j.isLt hlen⟩) ?_ ?_ ?_ ?_
  ·
    intro j hj
    simp
  ·
    intro a _ b _ h
    injection h with hval
    exact Fin.ext hval
  ·
    intro b _
    refine ⟨⟨b, Nat.lt_of_lt_of_eq b.isLt hlen.symm⟩, Finset.mem_univ _, Fin.ext rfl⟩
  ·
    intro j hj
    simp only [Pi.add_apply, Function.exp]
    have hjn : i.val + 1 - l + j.val < n := by
      have hjlen : j.val < n ⊓ ((i : ℕ) + u) - (i.val + 1 - l) :=
        Nat.lt_of_lt_of_eq j.isLt hlen_sub
      omega
    have hrel :
      A[i].getSliceFin ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ j =
        A[i] ⟨i.val + 1 - l + j.val, hjn⟩ := by
      rw [get_slice A[i] j hrelu0 hstop0]
      apply congrArg A[i]
      apply Fin.ext
      simp
    have hnat :
      A[i].getSliceFin ⟨((i + 1 - l : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ ⟨j, Nat.lt_of_lt_of_eq j.isLt hlen⟩ =
        A[i] ⟨i.val + 1 - l + j.val, hjn⟩ := by
      rw [get_slice A[i] ⟨j, Nat.lt_of_lt_of_eq j.isLt hlen⟩ (Int.natCast_nonneg _) hstop0]
      rfl
    have hcast :
      ((bias : Fin _ → ℝ) : Fin (Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) → ℝ) j =
        bias ⟨j, Nat.lt_of_lt_of_eq j.isLt hblock⟩ :=
      Vector.GetCast.eq.Get.of.Eq.fun hblock.symm bias j
    have hB := hcast.trans (hbias ⟨j, Nat.lt_of_lt_of_eq j.isLt hblock⟩)
    change Real.exp (_ + _) = Real.exp (_ + _)
    rw [show A[i, ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + u)] j = A[i] ⟨i.val + 1 - l + j.val, hjn⟩ from hrel]
    rw [show A[i, (i + 1 - l : ℕ): n ⊓ ((i : ℕ) + u)] ⟨j, Nat.lt_of_lt_of_eq j.isLt hlen⟩ = A[i] ⟨i.val + 1 - l + j.val, hjn⟩ from hnat]
    rw [hB]

/--
Log-sum-exp form of the biased band-masked softmax in PyTorch block layout.
The packed scores subtract the window log-sum-exp after adding the diagonal bias, matching the [Matrix PyTorch reassembly](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.logsumexp).
-/
@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
-- given
  (A : ℝ ^ (n × n))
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
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ),
      ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ (l ⊓ n + u ⊓ n - 1) = i) := by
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
      (l ⊓ n + u ⊓ n - 1) = (l ⊓ n - 1)) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((0 : ℕ) : ℤ), ((l ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((0 : ℕ) : ℤ), ((l ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1
        omega
      rw [hs]
      simp only [LengthSlice.eq.SubMin]
      omega
  have : Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1,
      ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩
      (l ⊓ n + u ⊓ n - 1) = u ⊓ n) := by
    refine ⟨?_⟩
    obtain rfl | hn := Nat.eq_zero_or_pos n
    · simp [Slice.length, Slice.Add_Mul_DivSub1Sign_2]
    · have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
      have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
          ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1, 1⟩ : Slice) =
        ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + u ⊓ n - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1 <;> omega
      rw [hs]
      simp only [LengthSlice.eq.SubMin]
      omega
  have : ∀ i : Fin (u ⊓ n), Fact (Slice.length ⟨((l ⊓ n : ℕ) : ℤ) - 1,
      ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ), 1⟩
      (l ⊓ n + u ⊓ n - 1) = (u ⊓ n - i)) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl1 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have hs : (⟨((l ⊓ n : ℕ) : ℤ) - 1,
        ((l ⊓ n : ℕ) : ℤ) + ((u ⊓ n : ℕ) : ℤ) - 1 - (i : ℤ), 1⟩ : Slice) =
      ⟨((l ⊓ n - 1 : ℕ) : ℤ), ((l ⊓ n + u ⊓ n - 1 - i : ℕ) : ℤ), 1⟩ := by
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
  have : ∀ i : Fin (n - u ⊓ n),
      Fact (i + u ⊓ n + (n - i - u ⊓ n) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  have : ∀ i : Fin (u ⊓ n),
      Fact (i + n - u ⊓ n + (u ⊓ n - i) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  have : Fact (l ⊓ n - 1 + 1 + (u ⊓ n - 1) = l ⊓ n + u ⊓ n - 1) := ⟨by have := NeZero.pos l; have := NeZero.pos u; have := NeZero.pos n; omega⟩
  have : ∀ i : Fin n,
      Fact (Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
        (i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1)) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := NeZero.pos l
    have hu := NeZero.pos u
    have hstart : ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
      omega
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin n,
      Fact ((i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1) =
        Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := NeZero.pos l
    have hu := NeZero.pos u
    have hstart : ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
      omega
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    omega
  let z : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[i, :i] : Fin i → ℝ) : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) : Fin (l ⊓ n - 1) → ℝ*)))
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
        ℝ* ^ (n × u ⊓ n)) :
      ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) + ((Matrix.hstack (Matrix.hstack (0 : ℝ ^ (n × l ⊓ n - 1)) ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ ^ (n × 1))) (0 : ℝ ^ (n × u ⊓ n - 1)) : ℝ ^ (n × l ⊓ n + u ⊓ n - 1)) : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) - (([i < n]
        ((A[i, ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + u)] + ((0 : Fin ((i : ℕ) ⊓ (l - 1)) → ℝ) ++ H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  (((A + H • 1 : ℝ ^ (n × n)) : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    ((Matrix.vstack
          ([i < l ⊓ n]
            (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ*).exp ++ (0 : Fin (n - i) → ℝ*) : Fin n → ℝ*))
          ([i < n - l ⊓ n]
            ((0 : Fin (i + 1) → ℝ*) ++ ((z[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ*).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ*) : Fin n → ℝ*)) :
          ℝ* ^ (n × n)) + (Matrix.vstack
            ([i < n - u ⊓ n]
              ((0 : Fin i → ℝ*) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - u ⊓ n) → ℝ*) : Fin n → ℝ*))
            ([i < u ⊓ n]
              ((0 : Fin (i + n - u ⊓ n) → ℝ*) ++ ((z[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ*).exp : Fin n → ℝ*)) :
            ℝ* ^ (n × n))) := by
-- proof
  intro _ _ _ ha _ hb₁ hc hd _ _ _ _ _ _ _ _ _ hwidth _ _
  have hl := NeZero.pos l
  have hu := NeZero.pos u
  have hwin (i : Fin n) := window_log (l := l) (u := u) A H i
  have hnorm (i : Fin n) : (A[i, (i + 1 - l : ℕ): n ⊓ (i + u)] + fun j : Fin _ => if (j : ℕ) = (i : ℕ) ⊓ (l - 1) then H[i] else 0) = (A + H • 1)[i, (i + 1 - l : ℕ): n ⊓ (i + u)] := by
    funext j
    simp only [Pi.add_apply, GetElem.getElem]
    revert j
    rw [← Nat.cast_add, ← Nat.cast_min]
    intro j
    simp only [GetGet_Slice.eq.Get_Add.fun, Matrix.Eq_Add_Ite_Get]
    split_ifs <;> first | rfl | omega
  let B (A : ℝ ^ (n × n)) : ℝ ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ (n × u ⊓ n)) :
      ℝ ^ (n × l ⊓ n + u ⊓ n - 1))
  have hcast {α : Type} {p q : ℕ} [Fact (p = q)] (M : α ^ (n × p)) :
    (M : α ^ (n × q)) = Matrix.reindex (Equiv.refl (Fin n)) (finCongr (Fact.out : p = q)) M := by
    obtain rfl : p = q := Fact.out
    ext x y
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_refl]
  have hBias : (Matrix.hstack (Matrix.hstack (0 : ℝ ^ (n × l ⊓ n - 1)) ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ ^ (n × 1))) (0 : ℝ ^ (n × u ⊓ n - 1)) : ℝ ^ (n × l ⊓ n + u ⊓ n - 1)) = ([i < n][j < l ⊓ n + u ⊓ n - 1] if (j : ℕ) = l ⊓ n - 1 then H[i] else 0 : ℝ ^ (n × l ⊓ n + u ⊓ n - 1)) := by
    ext i j
    dsimp only at hcast
    rw [hcast (p := l ⊓ n - 1 + 1 + (u ⊓ n - 1)) (q := l ⊓ n + u ⊓ n - 1)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have htr : ((H : Fin 1 → Fin n → ℝ)ᵀ) i 0 = H[i] := rfl
    have hi := i.isLt
    split_ifs <;> first | exact htr | rfl | omega
  let P (A : ℝ ^ (n × n)) : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[i, :i] : Fin i → ℝ) : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) : Fin (l ⊓ n - 1) → ℝ*)))
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
        ℝ* ^ (n × u ⊓ n)) :
      ℝ* ^ (n × l ⊓ n + u ⊓ n - 1))
  have hp (A : ℝ ^ (n × n)) (i : Fin n) (k : Fin (l ⊓ n + u ⊓ n - 1)) :
    P A i k = if l ⊓ n - 1 ≤ i.val + k.val ∧ i.val + k.val < n + (l ⊓ n - 1) then
      ↑(B A i k) else -∞ := by
    have hi := i.isLt
    simp only [P, B, hcast (p := l ⊓ n - 1 + u ⊓ n) (q := l ⊓ n + u ⊓ n - 1),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le (show l ⊓ n ≤ n from inf_le_right)),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel (show u ⊓ n ≤ n from inf_le_right)),
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> try omega
    all_goals try rfl
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin]; omega)
        [-Int.natCast_add, GetCast.eq.Get.of.Eq.fun, GetAppend.eq.Ite_Get.fun, GetElem.getElem]
    all_goals (try split_ifs) <;> first | rfl | exact mul_one _ | omega
  have hb : ([i < n][j < l ⊓ n + u ⊓ n - 1] if (j : ℕ) = l ⊓ n - 1 then H[i] else 0 : ℝ ^ (n × l ⊓ n + u ⊓ n - 1)) + B A = B (A + H • 1) := by
    ext i j
    have hi := i.isLt
    simp only [B, Matrix.add_apply, hcast (p := l ⊓ n - 1 + u ⊓ n) (q := l ⊓ n + u ⊓ n - 1),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le (show l ⊓ n ≤ n from inf_le_right)),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel (show u ⊓ n ≤ n from inf_le_right)),
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> try omega
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin]; omega)
        [-Int.natCast_add, GetCast.eq.Get.of.Eq.fun, GetAppend.eq.Ite_Get.fun, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try rfl
    all_goals
      try (exfalso; omega)
    all_goals
      rw [GetCast.eq.Get.of.Eq.fun, GetCast.eq.Get.of.Eq.fun]
      rw [get_slice _ _ (by omega) (by omega), get_slice _ _ (by omega) (by omega), Matrix.Eq_Add_Ite_Get]
      simp only [Fin.val_cast]
      split_ifs <;> try omega
    · exact add_comm _ _
    · exact (hc ⟨i, by omega⟩).out
    · exact (hc ⟨i, by omega⟩).out
    ·
      rw [_root_.add_comm]
      congr 2
      apply Fin.ext
      simp
      omega
    · exact (hd ⟨i.val - (n - u ⊓ n), by omega⟩).out
    · exact (hd ⟨i.val - (n - u ⊓ n), by omega⟩).out
    · rw [_root_.add_zero]
    · exact (ha ⟨i, by omega⟩).out
    · exact (ha ⟨i, by omega⟩).out
    · rw [_root_.add_zero]
    · exact (hb₁ ⟨i.val - l ⊓ n, by omega⟩).out
    · exact (hb₁ ⟨i.val - l ⊓ n, by omega⟩).out
    · rw [_root_.add_zero]
    · exact (hc ⟨i, by omega⟩).out
    · exact (hc ⟨i, by omega⟩).out
    · rw [_root_.add_zero]
    · exact (hd ⟨i.val - (n - u ⊓ n), by omega⟩).out
    · exact (hd ⟨i.val - (n - u ⊓ n), by omega⟩).out
  have hb := (_root_.add_comm _ _).trans hb
  let D := ([i < n][j < l ⊓ n + u ⊓ n - 1] if (j : ℕ) = l ⊓ n - 1 then H[i] else 0 : ℝ ^ (n × l ⊓ n + u ⊓ n - 1))
  have hpadd : P A + (D : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) = P (A + H • 1) := by
    ext i k
    rw [Matrix.add_apply, hp, hp, ← hb]
    split
    · rfl
    ·
      have hk : k.val ≠ l ⊓ n - 1 := by omega
      simp [D, Matrix.of_apply, hk]
  unfold P D at hpadd
  simp only [hwin, hBias, hpadd, hnorm]
  exact XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.logsumexp (l := l) (u := u) (A := A + H • 1)

/--
Log-sum-exp form of the biased band-masked softmax in TensorFlow block layout.
The packed scores subtract the window log-sum-exp after adding the diagonal bias, matching the [Matrix TensorFlow reassembly](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.logsumexp_tf).
-/
@[path]
private lemma tf
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  [NeZero (n : ℕ)]
-- given
  (A : ℝ ^ (n × n))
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
      Fact (Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n =
        (i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1)) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := NeZero.pos l
    have hu := NeZero.pos u
    have hstart : ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
      omega
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    omega
  have : ∀ i : Fin n,
      Fact ((i : ℕ) ⊓ (l - 1) + 1 + ((n - i) ⊓ u - 1) =
        Slice.length ⟨((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ), (n : ℤ) ⊓ ((i : ℤ) + u), 1⟩ n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have hl := NeZero.pos l
    have hu := NeZero.pos u
    have hstart : ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
      omega
    have hstop : (n : ℤ) ⊓ ((i : ℤ) + u) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [hstart, hstop, LengthSlice.eq.SubMin]
    omega
  let z : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[i, :i] : Fin i → ℝ) : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) : Fin (l ⊓ n - 1) → ℝ*)))
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
        ℝ* ^ (n × u ⊓ n)) :
      ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) + ((Matrix.hstack (Matrix.hstack (0 : ℝ ^ (n × l ⊓ n - 1)) ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ ^ (n × 1))) (0 : ℝ ^ (n × u ⊓ n - 1)) : ℝ ^ (n × l ⊓ n + u ⊓ n - 1)) : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) - (([i < n]
        ((A[i, ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + u)] + ((0 : Fin ((i : ℕ) ⊓ (l - 1)) → ℝ) ++ H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  (((A + H • 1 : ℝ ^ (n × n)) : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    ((Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - i - 1 : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ*).exp ++ (0 : Fin (n - i) → ℝ*) : Fin n → ℝ*))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ*) ++ ((z[i + l ⊓ n - 1]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ*).exp ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) + (Matrix.vstack
        ([i < n - (u ⊓ n - 1)]
          ((0 : Fin i → ℝ*) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - u ⊓ n) → ℝ*) : Fin n → ℝ*))
        ([i < u ⊓ n - 1]
          ((0 : Fin (n - u ⊓ n + i + 1) → ℝ*) ++ ((z[n - u ⊓ n + i + 1]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - i - 1 : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ*).exp : Fin n → ℝ*)) :
        ℝ* ^ (n × n))) := by
-- proof
  iterate 22 intro
  intro z i j
  have hl := NeZero.pos l
  have hu := NeZero.pos u
  have hn := NeZero.pos n
  have len {a b : ℤ} {m : ℕ} (ha : a ≥ 0) (hb : b ≥ 0) :
    Slice.length ⟨a, b, 1⟩ m = b.toNat ⊓ m - a.toNat := by
    lift a to ℕ using ha
    lift b to ℕ using hb
    simpa using LengthSlice.eq.SubMin b m a
  refine (main (l := l) (u := u) A H i j).trans (Hyperreal.XEq.of.Eq ?_)
  have hz : z =
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[i, :i] : Fin i → ℝ) : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) : Fin (l ⊓ n - 1) → ℝ*)))
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
        ℝ* ^ (n × u ⊓ n)) :
      ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) + ((Matrix.hstack (Matrix.hstack (0 : ℝ ^ (n × l ⊓ n - 1)) ((H : Fin 1 → Fin n → ℝ)ᵀ : ℝ ^ (n × 1))) (0 : ℝ ^ (n × u ⊓ n - 1)) : ℝ ^ (n × l ⊓ n + u ⊓ n - 1)) : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) - (([i < n]
        ((A[i, ((((i : ℤ) + 1 - (l : ℤ) : ℤ) : ℕ) : ℤ):(n : ℤ) ⊓ ((i : ℤ) + u)] + ((0 : Fin ((i : ℕ) ⊓ (l - 1)) → ℝ) ++ H[i] • (1 : Fin 1 → ℝ) ++ (0 : Fin ((n - i) ⊓ u - 1) → ℝ) : Fin _ → ℝ)).exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ := rfl
  rw [← hz]
  clear_value z
  simp only [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le (show l ⊓ n ≤ n from inf_le_right)),
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel (show u ⊓ n ≤ n from inf_le_right)),
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (show l ⊓ n - 1 + (n - (l ⊓ n - 1)) = n by omega),
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (show n - (u ⊓ n - 1) + (u ⊓ n - 1) = n by omega),
    Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply, GetElem.getElem]
  apply congrArg₂ (· + ·)
  all_goals split_ifs <;> try omega
  all_goals erw [GetCast.eq.Get.of.Eq.fun, GetCast.eq.Get.of.Eq.fun]
  all_goals try omega
  all_goals simp only [GetAppend.eq.Ite_Get.fun, Fin.val_cast]
  all_goals split_ifs <;> try omega
  all_goals try rfl
  all_goals simp only [Function.exp]
  all_goals erw [GetCast.eq.Get.of.Eq.fun, GetCast.eq.Get.of.Eq.fun]
  all_goals try (rw [len] <;> omega)
  all_goals
    rw [get_slice _ _ (by omega) (by omega), get_slice _ _ (by omega) (by omega)]
    apply congrArg Hyperreal.exp
    congr 1 <;> apply Fin.ext <;> simp only [Fin.val_cast] <;> omega


-- created on 2022-03-14
-- updated on 2026-12-25
