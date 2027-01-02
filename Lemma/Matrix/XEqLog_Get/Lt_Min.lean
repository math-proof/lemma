import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append
import Lemma.Hyperreal.XEqCoeLog.of.XEqCoe.Ne_0
open Matrix Hyperreal List
open scoped Matrix Transpose


/-- In the upper triangular block, the offset selects a valid log
probability. Unused tail entries of the last rows are padded with \(-\infty\). -/
@[path]
private lemma main
  [NeZero (u : ℕ)]
  {n : ℕ}
  {i : Fin n}
-- given
  (A : ℝ ^ (n × n))
  (h : Fin n → ℕ)
  (h₀ : h[i] < (n - i) ⊓ u) :
-- imply
  let z : ℝ* ^ (n × n) :=
    ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu) * ∞).softmax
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
  let z' : ℝ* ^ (n × n ⊓ u) :=
    (Matrix.vstack
      ([i < n - n ⊓ u] (((A : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:i + n ⊓ u] : Fin (n ⊓ u) → ℝ*))
      ([i < n ⊓ u] ((((A : ℝ* ^ (n × n))[n - n ⊓ u + i]'(by have := i.isLt; have := inf_le_left (a := n) (b := u); omega))[n - n ⊓ u + i:n] : Fin (n ⊓ u - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (n ⊓ u) → ℝ*)) :
      ℝ* ^ (n × n ⊓ u)) - (([i < n] (Real.log A[i, i:n ⊓ (i + u)].exp.sum : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  have : i.val + h[i] < n := by have := h₀; omega
  have : h[i] < n ⊓ u := by have := h₀; omega
  Log.log z[i][i + h[i]] ≈ z'[i][h[i]] := by
-- proof
  intro z _ _ _ _ _ _ _ z' hj hq
  let j : Fin n := ⟨i.val + h[i], hj⟩
  let q : Fin (n ⊓ u) := ⟨h[i], hq⟩
  change Log.log (z i j) ≈ z' i q
  have hrows : n - n ⊓ u + n ⊓ u = n := Nat.sub_add_cancel inf_le_left
  have hb : z ≈
    (Matrix.vstack
      ([t < n - n ⊓ u] ((0 : Fin t → ℝ*) ++ ((z'[t]'(by omega)).exp : Fin (n ⊓ u) → ℝ*) ++ (0 : Fin (n - t - n ⊓ u) → ℝ*) : Fin n → ℝ*))
      ([t < n ⊓ u] ((0 : Fin (n - n ⊓ u + t) → ℝ*) ++ ((z'[n - n ⊓ u + t]'(by omega))[:n ⊓ u - t].exp : Fin (n ⊓ u - t) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) :=
    XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append.upper_triangle (u := u) A
  have he : z i j ≈ Hyperreal.exp (z' i q) := by
    refine (hb i j).trans (XEq.of.Eq ?_)
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have hjq : j.val = i.val + q.val := rfl
    split_ifs
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, Function.exp, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try omega
    all_goals
      simp [hjq]
      try rw [Vector.GetCast.eq.Get.of.Eq.fun]
      try simp only [Fin.cast_mk]
      try simp only [Function.exp]
      try any_goals
        (have ht : i.val - (n - n ⊓ u) ≤ n ⊓ u := by omega
         have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val - (n - n ⊓ u) : ℕ) : ℤ), 1⟩ : Slice) =
             ⟨((0 : ℕ) : ℤ), ((n ⊓ u - (i.val - (n - n ⊓ u)) : ℕ) : ℤ), 1⟩ := by
           congr 1
           exact (Int.natCast_sub ht).symm
         rw [hs]
         rw [LengthSlice.eq.SubMin]
         omega)
      try any_goals
        (have ht : i.val - (n - n ⊓ u) ≤ n ⊓ u := by omega
         have hs : (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val - (n - n ⊓ u) : ℕ) : ℤ), 1⟩ : Slice) =
             ⟨((0 : ℕ) : ℤ), ((n ⊓ u - (i.val - (n - n ⊓ u)) : ℕ) : ℤ), 1⟩ := by
           congr 1
           exact (Int.natCast_sub ht).symm
         have hlen :
             (⟨((0 : ℕ) : ℤ), ((n ⊓ u - (i.val - (n - n ⊓ u)) : ℕ) : ℤ), 1⟩ : Slice).length (n ⊓ u) =
               n ⊓ u - (i.val - (n - n ⊓ u)) := by
           rw [LengthSlice.eq.SubMin]
           omega
         have hq' : q.val < n ⊓ u - (i.val - (n - n ⊓ u)) := by
           have := h₀
           have := q.isLt
           omega
         have hqslice : q.val < (⟨((0 : ℕ) : ℤ), ((n ⊓ u - (i.val - (n - n ⊓ u)) : ℕ) : ℤ), 1⟩ : Slice).length (n ⊓ u) := by
           rwa [hlen]
         have hget' :
             (z' i).getSliceFin ⟨((0 : ℕ) : ℤ), ((n ⊓ u - (i.val - (n - n ⊓ u)) : ℕ) : ℤ), 1⟩
               ⟨q.val, hqslice⟩ =
               z' i q := by
           rw [Vector.GetGet_Slice.eq.Get_Add.fun]
           congr 1
           apply Fin.ext
           simp
         have hslice_congr {s t : Slice} (h : s = t)
             (j : Fin (s.length (n ⊓ u))) :
             (z' i).getSliceFin s j =
               (z' i).getSliceFin t ⟨j.val, by simpa [h] using j.isLt⟩ := by
           subst h
           rfl
         have hqslice' : q.val < (⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val - (n - n ⊓ u) : ℕ) : ℤ), 1⟩ : Slice).length (n ⊓ u) := by
           rwa [hs, hlen]
         have hget :
             (z' i).getSliceFin ⟨(0 : ℤ), ((n ⊓ u : ℕ) : ℤ) - ((i.val - (n - n ⊓ u) : ℕ) : ℤ), 1⟩
               ⟨q.val, hqslice'⟩ =
               z' i q := by
           rwa [hslice_congr hs]
         rw [hget]
         rfl)
      try rfl
  have hr : z' i q = ((A i j - Real.log A[i, i:n ⊓ (i + u)].exp.sum : ℝ) : ℝ*) := by
    have sub_get (M : ℝ* ^ (n × n ⊓ u)) (v : Fin n → Fin 1 → ℝ*) :
      (M - v) i q = M i q - v i 0 := rfl
    have htr (v : Fin n → ℝ*) : (((v : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ) i 0 = v i := rfl
    unfold z'
    rw [sub_get, htr]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have hiq : i.val + q.val < n := hj
    split_ifs
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try omega
    all_goals
      try rw [Vector.GetCast.eq.Get.of.Eq.fun]
      try simp only [Fin.cast_mk]
    any_goals
      (have hs : (⟨((i.val : ℕ) : ℤ), ((i.val : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
          ⟨((i.val : ℕ) : ℤ), ((i.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
        congr 1)
      rw [hs]
      rw [LengthSlice.eq.SubMin]
      omega
    any_goals
      (have ht : i.val - (n - n ⊓ u) ≤ n ⊓ u := by omega
       have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((i.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
           ⟨((i.val : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
         congr 1
         first | omega | done
       rw [hs]
       rw [LengthSlice.eq.SubMin]
       omega)
    any_goals
      (have hs : (⟨((i.val : ℕ) : ℤ), ((i.val : ℕ) : ℤ) + ((n ⊓ u : ℕ) : ℤ), 1⟩ : Slice) =
          ⟨((i.val : ℕ) : ℤ), ((i.val + n ⊓ u : ℕ) : ℤ), 1⟩ := by
        congr 1
       have hslice_congr {s t : Slice} (h : s = t) (x : Fin n → ℝ*) (j' : Fin (s.length n)) :
           x.getSliceFin s j' =
             x.getSliceFin t ⟨j'.val, by simpa [h] using j'.isLt⟩ := by
         subst h
         rfl
       rw [hslice_congr hs]
       rw [Vector.GetGet_Slice.eq.Get_Add.fun]
       congr 1)
    any_goals
      (have hs : (⟨(↑n : ℤ) - ((n ⊓ u : ℕ) : ℤ) + ((i.val - (n - n ⊓ u) : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ : Slice) =
           ⟨((i.val : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ := by
         congr 1
         omega
       have hslice_congr {s t : Slice} (h : s = t) (x : Fin n → ℝ*) (j' : Fin (s.length n)) :
           x.getSliceFin s j' =
             x.getSliceFin t ⟨j'.val, by simpa [h] using j'.isLt⟩ := by
         subst h
         rfl
       rw [hslice_congr hs]
       rw [Vector.GetGet_Slice.eq.Get_Add.fun])
    all_goals try rw [← Hyperreal.coe_sub]
    change ((A i _ : ℝ) : ℝ*) = ((A i j : ℝ) : ℝ*)
    apply congrArg (fun k : Fin n => ((A i k : ℝ) : ℝ*))
    apply Fin.ext
    simp [j, q]
    all_goals try rw [← Hyperreal.coe_sub]
  rw [hr] at he ⊢
  rw [show ∀ x : ℝ, Hyperreal.exp x = ↑(x.exp) from fun _ => rfl] at he
  have hl := XEqCoeLog.of.XEqCoe.Ne_0 (Real.exp_ne_zero _) he
  rwa [Real.log_exp] at hl

/-- In the upper triangular TensorFlow block, the offset selects a valid
log probability even in the final rows padded with \(-\infty\). -/
@[path]
private lemma tf
  [NeZero (u : ℕ)]
  {n : ℕ}
  {i : Fin n}
-- given
  (A : ℝ ^ (n × n))
  (h : Fin n → ℕ)
  (h₀ : h[i] < (n - i) ⊓ u) :
-- imply
  let z : ℝ* ^ (n × n) :=
    ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)).tril (u - 1 : ℕ)).triu) * ∞).softmax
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
  let z' : ℝ* ^ (n × u ⊓ n) :=
    (Matrix.vstack
      ([i < n - (u ⊓ n - 1)] (((A : ℝ* ^ (n × n))[i]'(by have := i.isLt; omega))[i:(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
      ([i < u ⊓ n - 1] ((((A : ℝ* ^ (n × n))[n - (u ⊓ n - 1) + i]'(by have := i.isLt; omega))[(n - (u ⊓ n - 1) + i : ℕ):n] : Fin (u ⊓ n - 1 - i) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*)) : ℝ* ^ (n × u ⊓ n)) - (([i < n] (Real.log A[i, i:n ⊓ (i + u)].exp.sum : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  have : i.val + h[i] < n := by have := h₀; omega
  have : h[i] < u ⊓ n := by have := h₀; omega
  Log.log z[i][i + h[i]] ≈ z'[i][h[i]] := by
-- proof
  intro z _ _ _ _ _ _ _ z' hj hq
  let j : Fin n := ⟨i.val + h[i], hj⟩
  let q : Fin (u ⊓ n) := ⟨h[i], hq⟩
  change Log.log (z i j) ≈ z' i q
  have hrows : n - (u ⊓ n - 1) + (u ⊓ n - 1) = n := by omega
  have hb : z ≈
    (Matrix.vstack
      ([t < n - (u ⊓ n - 1)] ((0 : Fin t → ℝ*) ++ ((z'[t]'(by omega)).exp : Fin (u ⊓ n) → ℝ*) ++ (0 : Fin (n - t - u ⊓ n) → ℝ*) : Fin n → ℝ*))
      ([t < u ⊓ n - 1] ((0 : Fin (n - (u ⊓ n - 1) + t) → ℝ*) ++ ((z'[n - (u ⊓ n - 1) + t]'(by omega))[(0 : ℕ):(u ⊓ n - 1 - t : ℕ)].exp : Fin (u ⊓ n - 1 - t) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) :=
    XEqSoftmaxAdd_MulSubBandPart_0Sub_1_InftyVstackStackS_Append.upper_triangle_tf (u := u) A
  have he : z i j ≈ Hyperreal.exp (z' i q) := by
    refine (hb i j).trans (XEq.of.Eq ?_)
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have hjq : j.val = i.val + q.val := rfl
    split_ifs
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin, Fin.val_cast]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, Function.exp, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try omega
    all_goals
      simp [hjq]
      try rw [Vector.GetCast.eq.Get.of.Eq.fun]
      try simp only [Fin.cast_mk]
      try simp only [Function.exp, Vector.GetGet_Slice0.eq.Get.fun]
      all_goals try (erw [LengthSlice.eq.SubMin]; simp only [Nat.sub_zero]; omega)
      rfl
  have hr : z' i q = ((A i j - Real.log A[i, i:n ⊓ (i + u)].exp.sum : ℝ) : ℝ*) := by
    have sub_get (M : ℝ* ^ (n × u ⊓ n)) (v : Fin n → Fin 1 → ℝ*) :
      (M - v) i q = M i q - v i 0 := rfl
    have htr (v : Fin n → ℝ*) : (((v : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ) i 0 = v i := rfl
    unfold z'
    rw [sub_get, htr]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hrows]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    have hiq : i.val + q.val < n := hj
    split_ifs
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin]; omega)
        [-Int.natCast_add, Vector.GetCast.eq.Get.of.Eq.fun, Vector.GetAppend.eq.Ite_Get.fun, Vector.GetGet_Slice.eq.Get_Add.fun, GetElem.getElem]
    all_goals
      (try split_ifs) <;> try omega
    all_goals
      try rfl
    all_goals
      try rw [← Hyperreal.coe_sub]
  rw [hr] at he ⊢
  rw [show ∀ x : ℝ, Hyperreal.exp x = ↑(x.exp) from fun _ => rfl] at he
  have hl := XEqCoeLog.of.XEqCoe.Ne_0 (Real.exp_ne_zero _) he
  rwa [Real.log_exp] at hl


-- created on 2022-01-05
-- updated on 2027-01-02
