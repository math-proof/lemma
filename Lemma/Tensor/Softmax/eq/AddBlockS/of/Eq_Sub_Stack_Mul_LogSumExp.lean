import Lemma.Hyperreal.XEq.of.Eq
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append
import Lemma.Nat.EqAdd_Mul_DivSub1Sign_2
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Matrix Hyperreal List Vector Fin

open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma slice_length_zero
-- given
  (b n : ℕ) :
-- imply
  Slice.length ⟨0, b, 1⟩ n = b ⊓ n - 0 :=
-- proof
  LengthSlice.eq.SubMin b n 0


private lemma matrix_cast_apply {n a b : ℕ}
-- given
  (h : Matrix (Fin n) (Fin a) ℝ = Matrix (Fin n) (Fin b) ℝ)
  (hab : a = b)
  (M : Matrix (Fin n) (Fin a) ℝ)
  (i : Fin n)
  (j : Fin b) :
-- imply
  cast h M i j = M i ⟨j.val, by omega⟩ := by
-- proof
  subst hab
  rfl


private lemma cast_apply {a b : ℕ}
-- given
  (e : (Fin a → ℝ) = (Fin b → ℝ))
  (h : a = b)
  (x : Fin a → ℝ)
  (j : Fin b) :
-- imply
  cast e x j = x ⟨j.val, by omega⟩ := by
-- proof
  subst h
  rfl


private lemma append_apply {a b : ℕ}
-- given
  (x : Fin a → ℝ)
  (y : Fin b → ℝ)
  (j : Fin (a + b)) :
-- imply
  (x ++ y) j = if h : j.val < a then x ⟨j.val, h⟩ else y ⟨j.val - a, by omega⟩ := by
-- proof
  obtain ⟨k, hk⟩ := j
  change Fin.append x y ⟨k, hk⟩ = _
  split
  · rename_i h
    conv_lhs => rw [← Fin.castAdd_castLT b ⟨k, hk⟩ h, Fin.append_left]
    rfl
  · rename_i h
    conv_lhs => rw [← Fin.natAdd_subNat_cast (i := ⟨k, hk⟩) (Nat.le_of_not_gt h), Fin.append_right]
    rfl


private lemma slice_apply {a b n : ℕ}
-- given
  (x : Fin n → ℝ)
  (j : Fin (Slice.length ⟨(a : ℤ), (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨(a : ℤ), (b : ℤ), 1⟩ j =
    x ⟨a + j.val, by have hj := j.isLt; simp only [LengthSlice.eq.SubMin] at hj; omega⟩ := by
-- proof
  have hj := j.isLt
  simp only [LengthSlice.eq.SubMin] at hj
  exact Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun hj x


private lemma index_val
  (a b : ℤ)
  (n : ℕ)
  (i : Fin (Slice.length ⟨a, b, 1⟩ n)) :
  (Slice.indices ⟨a, b, 1⟩ n i).val =
    (Slice.Add_Mul_DivSub1Sign_2 n a).toNat + i.val := by
  simpa [GetElem.getElem, show (1 : ℤ) = ((1 : ℕ) : ℤ) from Nat.cast_one.symm] using
    GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0.fun (d := 1) (N := n) (a := a) (b := b)
      Nat.one_pos i


private lemma intCast_add_one
  (a : ℕ) :
  (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) := by
  omega


private lemma slice_zero {b n : ℕ}
-- given
  (x : Fin n → ℝ)
  (j : Fin (Slice.length ⟨0, (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨0, (b : ℤ), 1⟩ j =
    x ⟨0 + j.val, by have hj := j.isLt; simp only [slice_length_zero] at hj; omega⟩ :=
-- proof
  slice_apply (a := 0) (b := b) x j


/-- Log-sum-exp form of the PyTorch block softmax.

Each finite window is stored as the score minus the log of the window's exp-sum, and the scatter applies exp to those slices. The resulting matrix is the division form [Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append). -/

@[path]
private lemma main
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨Nat.add_sub_of_le inf_le_right⟩
  have : Fact (n - u ⊓ n + u ⊓ n = n) := ⟨Nat.sub_add_cancel inf_le_right⟩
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
  let L := l ⊓ n
  let U := u ⊓ n
  let s : ℕ → ℝ := fun t =>
    if ht : t < n then
      let i : Fin n := ⟨t, ht⟩
      (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum
    else
      0
  let z : ℝ ^ [n, L + U - 1] :=
    (Matrix.hstack (m := n) (n := L - 1)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - 1 - i) → ℝ) ++ ((A[i, :i] : Fin i → ℝ) - Real.log (s i.val)) : Fin (L - 1) → ℝ))
        ([i < n - L] ((A[i + L, i + 1:i + L] : Fin (L - 1) → ℝ) - Real.log (s (i.val + L)))))
      (Matrix.vstack
        ([i < n - U] ((A[i, i:i + U] : Fin U → ℝ) - Real.log (s i.val)))
        ([i < U] (((A[i + n - U, i + n - U:n] : Fin (U - i) → ℝ) - Real.log (s (i.val + n - U))) ++ (0 : Fin i → ℝ) : Fin U → ℝ)) :
        ℝ ^ [n, U]) :
      ℝ ^ [n, L + U - 1])
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
          ([i < L]
            (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[L - 1 - i: L - 1] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
          ([i < n - L]
            ((0 : Fin (i + 1) → ℝ) ++ ((z[i + L]'(by omega))[0: L - 1] : Fin (L - 1) → ℝ).exp ++ (0 : Fin (n - i - L) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) + (Matrix.vstack
            ([i < n - U]
              ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[L - 1: L + U - 1] : Fin U → ℝ).exp ++ (0 : Fin (n - i - U) → ℝ) : Fin n → ℝ))
            ([i < U]
              ((0 : Fin (i + n - U) → ℝ) ++ ((z[i + n - U]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[L - 1: L + U - 1 - i] : Fin (U - i) → ℝ).exp : Fin n → ℝ)) :
            ℝ ^ [n, n]))
 := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L U s z i j
  have hspos (t : Fin n) : 0 < s t.val := by
    have ht : t.val < n := t.isLt
    simp only [s]
    rw [dite_eq_left ht]
    let row : Fin n := ⟨t.val, ht⟩
    change 0 < (A[row, relu (row + 1 - l): n ⊓ (row + u)].exp).sum
    rw [Function.sum, finsum_eq_sum_of_fintype]
    refine Finset.sum_pos (fun _ _ => Real.exp_pos _) ?_
    rw [Finset.univ_nonempty_iff]
    refine ⟨⟨0, ?_⟩⟩
    have hstart : relu ((row : ℤ) + 1 - (l : ℤ)) = ((row.val + 1 - l : ℕ) : ℤ) := by
      unfold relu
      obtain h | h := le_total (row.val + 1) l
      · have h0 : row.val + 1 - l = 0 := Nat.sub_eq_zero_of_le h
        rw [h0, Nat.cast_zero]
        apply max_eq_right
        omega
      · have hnat : ((row.val + 1 - l : ℕ) : ℤ) = (row : ℤ) + 1 - (l : ℤ) := by
          rw [Nat.cast_sub h]
          norm_num
        rw [hnat]
        apply max_eq_left
        omega
    have hstop : (n : ℤ) ⊓ ((row : ℤ) + (u : ℤ)) = ((n ⊓ (row.val + u) : ℕ) : ℤ) := by
      rw [Nat.cast_min, Nat.cast_add]
    rw [show (⟨relu ((row : ℤ) + 1 - (l : ℤ)), (n : ℤ) ⊓ ((row : ℤ) + (u : ℤ)), 1⟩ : Slice) =
        ⟨((row.val + 1 - l : ℕ) : ℤ), ((n ⊓ (row.val + u) : ℕ) : ℤ), 1⟩ by
      rw [hstart, hstop]]
    rw [LengthSlice.eq.SubMin]
    simp
    clear hstart hstop
    have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
    have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have hrow := row.isLt
    omega
  have hz (r : Fin n) (c : Fin (L + U - 1)) :
      z r c =
        if h : L - 1 ≤ r.val + c.val ∧ r.val + c.val - (L - 1) < n then
          A r ⟨r.val + c.val - (L - 1), h.2⟩ - Real.log (s r.val)
        else
          0 := by
    dsimp only [z]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.add_sub_of_le (show L ≤ n by dsimp only [L]; exact inf_le_right)),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.sub_add_cancel (show U ≤ n by dsimp only [U]; exact inf_le_right))]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
      Equiv.refl_apply]
    have hW : L - 1 + U = L + U - 1 := by
      dsimp only [L, U]
      exact Fact.out
    split_ifs <;> try omega
    all_goals rw [matrix_cast_apply (hab := hW)]
    all_goals simp only [Matrix.of_apply]
    all_goals split_ifs <;> try omega
    all_goals try simp
      (disch := first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin]; omega)
      [-Int.natCast_add, cast_apply, append_apply, slice_apply]
    all_goals (try split_ifs) <;> try omega
    all_goals try simp
      (disch := first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin, Fin.val_cast]; omega)
      [-Int.natCast_add, cast_apply, slice_apply, slice_zero, Fin.val_cast, GetElem.getElem]
    all_goals try rw [cast_apply (h := by
      first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin]; omega)]
    all_goals try dsimp only [HSub.hSub]
    all_goals try rw [cast_apply (h := by
      first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin]; omega)]
    all_goals try rw [slice_zero]
    all_goals try rw [slice_apply]
    all_goals try simp only [HSub.hSub, HAdd.hAdd, Fin.val_mk, Fin.val_cast]
    all_goals try congr 1
    all_goals try congr 1
    all_goals try congr 1
    all_goals try apply Fin.ext
    all_goals try omega
    all_goals try simp only [
      show ∀ a b : ℕ, Add.add a b = a + b from fun _ _ => rfl,
      show ∀ a b : ℕ, Sub.sub a b = a - b from fun _ _ => rfl]
    all_goals try omega
    all_goals try simp only [instCoeDepFunFin]
    all_goals try rw [cast_apply (h := Fact.out)]
    on_goal 3 =>
      rw [show (⟨r.val - (n - U) + n - U, by
          dsimp only [U]
          have := r.isLt
          omega⟩ : Fin n) = r by
        apply Fin.ext
        dsimp only [U]
        have := r.isLt
        omega]
    all_goals simp only [Function.getSliceFin]
    all_goals try apply congrArg
    all_goals try apply Fin.ext
    all_goals try rw [index_val]
    all_goals try simp only [
      show ∀ a b : ℤ, Add.add a b = a + b from fun _ _ => rfl,
      show ∀ a b : ℤ, Sub.sub a b = a - b from fun _ _ => rfl]
    all_goals try rw [intCast_add_one]
    all_goals try rw [Nat.EqAdd_Mul_DivSub1Sign_2]
    all_goals try simp only [Int.toNat_natCast,
      show ∀ a b : ℕ, Sub.sub a b = a - b from fun _ _ => rfl,
      show ∀ a b : ℕ, Add.add a b = a + b from fun _ _ => rfl]
    all_goals try omega
    rw [show
        (HSub.hSub (HAdd.hAdd (↑(HSub.hSub r.val (n - U)) : ℤ) (↑n)) (↑U)) = (↑r.val : ℤ) by
        dsimp only [U]
        have hr := r.isLt
        omega]
    rw [Nat.EqAdd_Mul_DivSub1Sign_2]
    simp only [Int.toNat_natCast]
    omega
  have hblock {k : ℕ} (v : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
      (v - Real.log c).exp = v.exp / c := by
    funext t
    simp only [Function.exp, Exp.exp]
    rw [show (v - Real.log c) t = v t - Real.log c by rfl]
    rw [Real.exp_sub, Real.exp_log hc]
    rfl
  have hscalar {x c : ℝ} (hc : 0 < c) : Real.exp (x - Real.log c) = Real.exp x / c := by
    rw [Real.exp_sub, Real.exp_log hc]
  have hmat :=
    XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append (l := l) (u := u) A
  refine (hmat i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  let zB : ℝ ^ [n, L + U - 1] :=
    (Matrix.hstack (m := n) (n := L - 1)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (L - 1) → ℝ))
        ([i < n - L] (A[i + L, i + 1:i + L].exp : Fin (L - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - U] (A[i, i:i + U].exp : Fin U → ℝ))
        ([i < U] ((A[i + n - U, i + n - U:n].exp : Fin (U - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin U → ℝ)) :
        ℝ ^ [n, U]) :
      ℝ ^ [n, L + U - 1])
  let zH : ℝ ^ [n, L + U - 1] :=
    zB / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum))ᵀ
  have hzB (r : Fin n) (c : Fin (L + U - 1)) :
      zB r c =
        if h : L - 1 ≤ r.val + c.val ∧ r.val + c.val - (L - 1) < n then
          Real.exp (A r ⟨r.val + c.val - (L - 1), h.2⟩)
        else
          0:= by
    dsimp only [zB]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.add_sub_of_le (show L ≤ n by dsimp only [L]; exact inf_le_right)),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.sub_add_cancel (show U ≤ n by dsimp only [U]; exact inf_le_right))]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
      Equiv.refl_apply]
    have hW : L - 1 + U = L + U - 1 := by
      dsimp only [L, U]
      exact Fact.out
    split_ifs <;> try omega
    all_goals rw [matrix_cast_apply (hab := hW)]
    all_goals simp only [Matrix.of_apply]
    all_goals split_ifs <;> try omega
    all_goals try simp
      (disch := first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin]; omega)
      [Function.exp, Exp.exp, -Int.natCast_add, cast_apply, append_apply, slice_apply]
    all_goals (try split_ifs) <;> try omega
    all_goals try simp
      (disch := first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin, Fin.val_cast]; omega)
      [Function.exp, Exp.exp, -Int.natCast_add, cast_apply, slice_apply, slice_zero, Fin.val_cast, GetElem.getElem]
    all_goals try rw [cast_apply (h := by
      first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin]; omega)]
    all_goals try dsimp only [HSub.hSub]
    all_goals try rw [cast_apply (h := by
      first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin]; omega)]
    all_goals try rw [slice_zero]
    all_goals try rw [slice_apply]
    all_goals try rw [cast_apply (h := Fact.out)]
    all_goals try rw [cast_apply (h := by
      first | omega | simp only [slice_length_zero, LengthSlice.eq.SubMin]; omega)]
    all_goals try simp only [Function.exp, Exp.exp]
    all_goals try apply congrArg Real.exp
    all_goals try simp only [Function.getSliceFin]
    all_goals try congr 1
    all_goals try apply Fin.ext
    all_goals try rw [index_val]
    all_goals try simp only [
      show ∀ a b : ℤ, Add.add a b = a + b from fun _ _ => rfl,
      show ∀ a b : ℤ, Sub.sub a b = a - b from fun _ _ => rfl]
    all_goals try rw [intCast_add_one]
    all_goals try rw [Nat.EqAdd_Mul_DivSub1Sign_2]
    all_goals try simp only [Int.toNat_natCast,
      show ∀ a b : ℕ, Sub.sub a b = a - b from fun _ _ => rfl,
      show ∀ a b : ℕ, Add.add a b = a + b from fun _ _ => rfl]
    all_goals try simp only [
      show ∀ a b : ℤ, Add.add a b = a + b from fun _ _ => rfl,
      show ∀ a b : ℤ, Sub.sub a b = a - b from fun _ _ => rfl]
    all_goals try omega
    all_goals try rw [show
        (HSub.hSub (HAdd.hAdd (↑(HSub.hSub r.val (n - U)) : ℤ) (↑n)) (↑U)) = (↑r.val : ℤ) by
        dsimp only [U]
        have hr := r.isLt
        omega]
    all_goals try rw [Nat.EqAdd_Mul_DivSub1Sign_2]
    all_goals try simp only [Int.toNat_natCast]
    all_goals try omega
    all_goals trace_state
    all_goals sorry

  have hzH (r : Fin n) (c : Fin (L + U - 1)) :
      zH r c =
        if h : L - 1 ≤ r.val + c.val ∧ r.val + c.val - (L - 1) < n then
          Real.exp (A r ⟨r.val + c.val - (L - 1), h.2⟩) / s r.val
        else
          0 := by
    have hdiv (M : ℝ ^ [n, L + U - 1]) :
        (M / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum))ᵀ) r c =
          M r c / (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum := by
      rfl
    dsimp only [zH]
    rw [hdiv]
    have hs_r : s r.val = (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum := by
      simp only [s]
      rw [dite_eq_left r.isLt]
    rw [hzB, hs_r]
    split_ifs with h
    · rfl
    · rw [zero_div]

  let Hleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < L]
        (((zH[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[L - 1 - i: L - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - L]
        ((0 : Fin (i + 1) → ℝ) ++ ((zH[i + L]'(by omega))[0: L - 1] : Fin (L - 1) → ℝ) ++ (0 : Fin (n - i - L) → ℝ) : Fin n → ℝ))
  let Hright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - U]
        ((0 : Fin i → ℝ) ++ ((zH[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[L - 1: L + U - 1] : Fin U → ℝ) ++ (0 : Fin (n - i - U) → ℝ) : Fin n → ℝ))
      ([i < U]
        ((0 : Fin (i + n - U) → ℝ) ++ ((zH[i + n - U]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[L - 1: L + U - 1 - i] : Fin (U - i) → ℝ) : Fin n → ℝ))
  let Tleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < L]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[L - 1 - i: L - 1] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - L]
        ((0 : Fin (i + 1) → ℝ) ++ ((z[i + L]'(by omega))[0: L - 1] : Fin (L - 1) → ℝ).exp ++ (0 : Fin (n - i - L) → ℝ) : Fin n → ℝ))
  let Tright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - U]
        ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[L - 1: L + U - 1] : Fin U → ℝ).exp ++ (0 : Fin (n - i - U) → ℝ) : Fin n → ℝ))
      ([i < U]
        ((0 : Fin (i + n - U) → ℝ) ++ ((z[i + n - U]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[L - 1: L + U - 1 - i] : Fin (U - i) → ℝ).exp : Fin n → ℝ))
  change ((Hleft + Hright : ℝ ^ [n, n]) i j) = ((Tleft + Tright : ℝ ^ [n, n]) i j)
  rw [Matrix.add_apply, Matrix.add_apply]
  have hTL : Hleft = Tleft := by
    apply Matrix.ext
    intro r c
    have hr := r.isLt
    have hLn : L ≤ n := by dsimp only [L]; exact inf_le_right
    have hUn : U ≤ n := by dsimp only [U]; exact inf_le_right
    have hlpos : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
    have hupos : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
    have hnpos : 0 < n := by omega
    have hLpos : 0 < L := by dsimp only [L]; exact Nat.lt_min.mpr ⟨hlpos, hnpos⟩
    have hUpos : 0 < U := by dsimp only [U]; exact Nat.lt_min.mpr ⟨hupos, hnpos⟩
    have hcast_fin {a b : ℕ} (h : a = b) (x : Fin a) :
        Fin.cast h x = ⟨x.val, by omega⟩ := by
      ext; simp
    have hslice_pos (q : Fin L) :
        (⟨↑L - 1 - ↑↑q, ↑L - 1, 1⟩ : Slice).length (L + U - 1) = q.val := by
      have hs : (⟨↑L - 1 - ↑↑q, ↑L - 1, 1⟩ : Slice) =
          ⟨((L - 1 - q.val : ℕ) : ℤ), ((L - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1 <;> omega
      rw [hs, LengthSlice.eq.SubMin]
      have := q.isLt
      omega
    have hslice_zero :
        (⟨0, ↑L - 1, 1⟩ : Slice).length (L + U - 1) = L - 1 := by
      have hs : (⟨0, ↑L - 1, 1⟩ : Slice) =
          ⟨((0 : ℕ) : ℤ), ((L - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1; omega
      rw [hs, LengthSlice.eq.SubMin]
      omega
    simp only [Hleft, Tleft]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le hLn)]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le hLn)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      hcast_fin, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply]
    by_cases hrL : r.val < L
    · simp only [dite_eq_left hrL]
      rw [cast_apply (h := by omega)]
      rw [cast_apply (h := by omega)]
      simp only [append_apply]
      by_cases hc : c.val < r.val
      · simp only [dite_eq_left hc]
        simp only [Function.exp, Exp.exp]
        rw [cast_apply (h := hslice_pos ⟨r.val, hrL⟩)]
        rw [cast_apply (h := hslice_pos ⟨r.val, hrL⟩)]
        simp only [Function.getSliceFin]
        simp only [GetElem.getElem]
        rw [hzH]
        rw [hz]
        rw [index_val]
        have hidx : (Slice.Add_Mul_DivSub1Sign_2 (L + U - 1) ((L : ℤ) - 1 - (r : ℤ))).toNat = L - 1 - r.val := by
          rw [show ((L : ℤ) - 1 - (r : ℤ)) = ((L - 1 - r.val : ℕ) : ℤ) by omega]
          rw [Nat.EqAdd_Mul_DivSub1Sign_2]
          simp
        have hcol : r.val + (L - 1 - r.val + c.val) - (L - 1) = c.val := by omega
        have hle : L - 1 ≤ r.val + (L - 1 - r.val + c.val) := by omega
        have hlt : r.val + (L - 1 - r.val + c.val) - (L - 1) < n := by omega
        simp only [hidx]
        simp only [hcol, hle, hlt, and_self, dite_true]
        simp only [c.isLt, true_and, dite_true]
        rw [hscalar (hspos r)]
      · simp only [dite_eq_right hc]
    · simp only [dite_eq_right hrL]
      rw [cast_apply (h := by omega)]
      rw [cast_apply (h := by omega)]
      simp only [append_apply]
      have hrsub : r.val - L + L = r.val := by omega
      have hrcond : r.val - L + 1 + (L - 1) = r.val := by omega
      by_cases hc1 : c.val < r.val - L + 1
      · have hcr : c.val < r.val := by omega
        simp only [hrcond, dite_eq_left hcr, dite_eq_left hc1]
      · by_cases hcr : c.val < r.val
        · simp only [hrcond, dite_eq_left hcr, dite_eq_right hc1]
          simp only [hrsub]
          rw [cast_apply (h := hslice_zero)]
          simp only [Function.exp, Exp.exp]
          rw [cast_apply (h := hslice_zero)]
          simp only [Function.getSliceFin, GetElem.getElem]
          rw [hzH]
          rw [hz]
          rw [index_val]
          have hidx0 : (Slice.Add_Mul_DivSub1Sign_2 (L + U - 1) (0 : ℤ)).toNat = 0 := by
            unfold Slice.Add_Mul_DivSub1Sign_2
            simp
          have hcol : r.val + (c.val - (r.val - L + 1)) - (L - 1) = c.val := by omega
          have hle : L - 1 ≤ r.val + (c.val - (r.val - L + 1)) := by omega
          have hlt : r.val + (c.val - (r.val - L + 1)) - (L - 1) < n := by omega
          simp only [hidx0, _root_.zero_add]
          simp only [hcol, hle, hlt, and_self, dite_true]
          simp only [c.isLt, true_and, dite_true]
          rw [hscalar (hspos r)]
        · simp only [hrcond, dite_eq_right hcr]
  have hTR : Hright = Tright := by
    apply Matrix.ext
    intro r c
    have hr := r.isLt
    have hLn : L ≤ n := by dsimp only [L]; exact inf_le_right
    have hUn : U ≤ n := by dsimp only [U]; exact inf_le_right
    have hlpos : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
    have hupos : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
    have hnpos : 0 < n := by omega
    have hLpos : 0 < L := by dsimp only [L]; exact Nat.lt_min.mpr ⟨hlpos, hnpos⟩
    have hUpos : 0 < U := by dsimp only [U]; exact Nat.lt_min.mpr ⟨hupos, hnpos⟩
    have hcast_fin {a b : ℕ} (h : a = b) (x : Fin a) :
        Fin.cast h x = ⟨x.val, by omega⟩ := by
      ext; simp
    have hslice_U :
        (⟨↑L - 1, ↑L + ↑U - 1, 1⟩ : Slice).length (L + U - 1) = U := by
      have hs : (⟨↑L - 1, ↑L + ↑U - 1, 1⟩ : Slice) =
          ⟨((L - 1 : ℕ) : ℤ), ((L + U - 1 : ℕ) : ℤ), 1⟩ := by
        congr 1 <;> omega
      rw [hs, LengthSlice.eq.SubMin]
      omega
    have hslice_Usub (q : Fin U) :
        (⟨↑L - 1, ↑L + ↑U - 1 - ↑↑q, 1⟩ : Slice).length (L + U - 1) = U - q.val := by
      have hs : (⟨↑L - 1, ↑L + ↑U - 1 - ↑↑q, 1⟩ : Slice) =
          ⟨((L - 1 : ℕ) : ℤ), ((L + U - 1 - q.val : ℕ) : ℤ), 1⟩ := by
        congr 1 <;> omega
      rw [hs, LengthSlice.eq.SubMin]
      have := q.isLt
      omega
    simp only [Hright, Tright]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hUn)]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hUn)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      hcast_fin, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply]
    by_cases hrU : r.val < n - U
    · simp only [dite_eq_left hrU]
      rw [cast_apply (h := by omega)]
      rw [cast_apply (h := by omega)]
      simp only [append_apply]
      by_cases hc : c.val < r.val
      · have hcrU : c.val < r.val + U := by omega
        simp only [dite_eq_left hcrU, dite_eq_left hc]
      · by_cases hcrU : c.val < r.val + U
        · simp only [dite_eq_left hcrU, dite_eq_right hc]
          rw [cast_apply (h := hslice_U)]
          simp only [Function.exp, Exp.exp]
          rw [cast_apply (h := hslice_U)]
          simp only [Function.getSliceFin, GetElem.getElem]
          rw [hzH]
          rw [hz]
          rw [index_val]
          have hidx : (Slice.Add_Mul_DivSub1Sign_2 (L + U - 1) ((L : ℤ) - 1)).toNat = L - 1 := by
            rw [show ((L : ℤ) - 1) = ((L - 1 : ℕ) : ℤ) by omega]
            rw [Nat.EqAdd_Mul_DivSub1Sign_2]
            simp
          have hcol : r.val + (L - 1 + (c.val - r.val)) - (L - 1) = c.val := by omega
          have hle : L - 1 ≤ r.val + (L - 1 + (c.val - r.val)) := by omega
          have hlt : r.val + (L - 1 + (c.val - r.val)) - (L - 1) < n := by omega
          simp only [hidx, Fin.val_mk]
          simp only [hcol, hle, hlt, and_self, dite_true]
          simp only [c.isLt, true_and, dite_true]
          rw [hscalar (hspos r)]
        · simp only [dite_eq_right hcrU]
    · simp only [dite_eq_right hrU]
      rw [cast_apply (h := by omega)]
      rw [cast_apply (h := by omega)]
      simp only [append_apply]
      have hrsub : r.val - (n - U) + n - U = r.val := by omega
      by_cases hc : c.val < r.val
      · simp only [hrsub, dite_eq_left hc]
      · simp only [hrsub, dite_eq_right hc]
        let q : Fin U := ⟨r.val - (n - U), by omega⟩
        rw [cast_apply (h := hslice_Usub q)]
        simp only [Function.exp, Exp.exp]
        rw [cast_apply (h := hslice_Usub q)]
        simp only [Function.getSliceFin, GetElem.getElem]
        rw [hzH]
        rw [hz]
        rw [index_val]
        have hidx : (Slice.Add_Mul_DivSub1Sign_2 (L + U - 1) ((L : ℤ) - 1)).toNat = L - 1 := by
          rw [show ((L : ℤ) - 1) = ((L - 1 : ℕ) : ℤ) by omega]
          rw [Nat.EqAdd_Mul_DivSub1Sign_2]
          simp
        have hcol : r.val + (L - 1 + (c.val - r.val)) - (L - 1) = c.val := by omega
        have hle : L - 1 ≤ r.val + (L - 1 + (c.val - r.val)) := by omega
        have hlt : r.val + (L - 1 + (c.val - r.val)) - (L - 1) < n := by omega
        simp only [hidx, Fin.val_mk]
        simp only [hcol, hle, hlt, and_self, dite_true]
        simp only [c.isLt, true_and, dite_true]
        rw [hscalar (hspos r)]
  rw [hTL, hTR]

/-- Log-sum-exp form of the TensorFlow block softmax.

The row partition matches [Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf): the boundary rows sit in the lower blocks, and exp is applied to each scattered finite slice. -/

@[path]
private lemma tf
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  let L := l ⊓ n - 1
  let U := u ⊓ n - 1
  have : Fact (L + (n - L) = n) := ⟨by unfold L; omega⟩
  have : Fact (n - U + U = n) := ⟨by unfold U; omega⟩
  have : ∀ i : Fin L, Fact (L - i.val + i.val = L) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin L, Fact (i.val + (n - i.val) = n) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin (n - L), Fact (i.val + L + (n - i.val - L) = n) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin (n - U), Fact (i.val + U + 1 + (n - i.val - U - 1) = n) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin U, Fact (U - i.val + (i.val + 1) = U + 1) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin U, Fact (n - U + i.val + (U - i.val) = n) := fun i => ⟨by have := i.isLt; dsimp only [L, U] at *; omega⟩
  have : ∀ i : Fin L, Fact (Slice.length ⟨0, i.val, 1⟩ n = i.val) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [slice_length_zero]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin (n - L), Fact (Slice.length ⟨i.val, ↑(i.val + L), 1⟩ n = L) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin (n - U), Fact (Slice.length ⟨i.val, ↑(i.val + U + 1), 1⟩ n = U + 1) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin U, Fact (Slice.length ⟨↑(n - U + i.val), n, 1⟩ n = U - i.val) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin L, Fact (Slice.length ⟨↑(L - i.val), L, 1⟩ (L + U + 1) = i.val) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : Fact (Slice.length ⟨0, L, 1⟩ (L + U + 1) = L) := by
    refine ⟨?_⟩
    rw [slice_length_zero]
    dsimp only [L, U] at *
    omega
  have : Fact (Slice.length ⟨L, ↑(L + U + 1), 1⟩ (L + U + 1) = U + 1) := by
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin U, Fact (Slice.length ⟨L, ↑(L + U - i.val), 1⟩ (L + U + 1) = U - i.val) := by
    intro i
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  let s : ℕ → ℝ := fun t =>
    if ht : t < n then
      let i : Fin n := ⟨t, ht⟩
      (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum
    else
      0
  let z : ℝ ^ [n, L + U + 1] :=
    (Matrix.hstack (m := n) (n := L)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - i) → ℝ) ++ ((A[i, 0:i] : Fin i → ℝ) - Real.log (s i.val)) : Fin L → ℝ))
        ([i < n - L] ((A[i + L, i:(i + L : ℕ)] : Fin L → ℝ) - Real.log (s (i.val + L)))))
      (Matrix.vstack
        ([i < n - U] ((A[i, i:(i + U + 1 : ℕ)] : Fin (U + 1) → ℝ) - Real.log (s i.val)))
        ([i < U] (((A[n - U + i, (n - U + i : ℕ):n] : Fin (U - i) → ℝ) - Real.log (s (n - U + i.val))) ++ (0 : Fin (i + 1) → ℝ) : Fin (U + 1) → ℝ)) :
        ℝ ^ [n, U + 1]))
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
      ([i < L] (((z[i]'(by unfold L at *; omega))[(L - i : ℕ):L] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - L] ((0 : Fin i → ℝ) ++ ((z[i + L]'(by omega))[0:L] : Fin L → ℝ).exp ++ (0 : Fin (n - i - L) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) + (Matrix.vstack
      ([i < n - U] ((0 : Fin i → ℝ) ++ ((z[i]'(by omega))[L:(L + U + 1 : ℕ)] : Fin (U + 1) → ℝ).exp ++ (0 : Fin (n - i - U - 1) → ℝ) : Fin n → ℝ))
      ([i < U] ((0 : Fin (n - U + i) → ℝ) ++ ((z[n - U + i]'(by unfold U at *; omega))[L:(L + U - i : ℕ)] : Fin (U - i) → ℝ).exp : Fin n → ℝ)) :
      ℝ ^ [n, n]))
 := by
-- proof
  intro L U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s z i j
  have hmat :=
    XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) A
  refine (hmat i j).trans (XEq.of.Eq ?_)
  sorry


-- created on 2022-01-03
-- updated on 2026-12-15
