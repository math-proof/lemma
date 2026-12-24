import Lemma.Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1
import Def.Matrix_Fin.FunctionFinS
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append
import Lemma.Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPart_Sub_10_InftyId.eq.SubAddArgmax₁_1Min
import Instance.CoeOut.FunctionFinS.FunctionFin_Int
open List Matrix
open scoped Matrix Transpose
set_option maxHeartbeats 950000


local macro "prove_window_entry" : tactic =>
  `(tactic| (
    split_ifs <;> try omega
    all_goals
      simp only [GetElem.getElem]
      rw [Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals try rw [Vector.GetAppend.eq.Ite_Get.fun]
    all_goals try simp only [Fin.val_cast]
    all_goals try split_ifs
    all_goals try omega
    all_goals try rw [Vector.GetCast.eq.Get.of.Eq.fun]
    all_goals try rw [Vector.GetGet_Slice.eq.Get_Add.fun]
    all_goals try exact mul_one (-∞ : ℝ*)
    all_goals try rw [LengthSlice.eq.SubMin]
    all_goals try omega
    all_goals
      try simp only [Matrix.of_apply, Fin.val_cast]
      congr 2 <;> apply Fin.ext <;> simp <;> omega))

@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (u : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : n > 0 := NeZero.pos n
  have : u > 0 := NeZero.pos u
  have : Fact (n - u ⊓ n + u ⊓ n = n) := ⟨by omega⟩
  have : ∀ i : Fin (n - u ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i + u ⊓ n : ℕ) : ℤ), 1⟩ n = u ⊓ n) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (u ⊓ n), Fact (u ⊓ n - i + (i : ℕ) = u ⊓ n) := by
    intro i
    exact ⟨by omega⟩
  have : ∀ i : Fin (u ⊓ n), Fact (Slice.length ⟨((i + n - u ⊓ n : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = u ⊓ n - i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : NeZero (u ⊓ n) := ⟨by omega⟩
  let z : ℝ* ^ [n, u ⊓ n] :=
    (Matrix.vstack
        ([i < n - u ⊓ n] ((A : ℝ* ^ [n, n])[(i : ℕ), (i : ℕ):(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A : ℝ* ^ [n, n])[(i + n - u ⊓ n : ℕ), (i + n - u ⊓ n : ℕ):(n : ℕ)] : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) : ℝ* ^ [n, u ⊓ n]) - (([i < n] (A[i, i:n ⊓ (i + u)].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax.argmax₁ : Fin n → ℤ) - (id : Fin n → _)) =
    (z.argmax₁ : Fin n → ℤ) := by
-- proof
  intro hn hu h0 h1 h2 h3 _ z
  rw [← sub_zero (z.argmax₁ : Fin n → ℤ)]
  apply SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1 (A := A) (d := 0) _ (by omega) (by omega)
  intro i k
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h0.out]
  simp only [Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  prove_window_entry

@[path]
private lemma tf
  [NeZero (n : ℕ)] [NeZero (u : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : n > 0 := NeZero.pos n
  have : u > 0 := NeZero.pos u
  have : Fact (n - u ⊓ n + 1 + (u ⊓ n - 1) = n) := ⟨by omega⟩
  have : ∀ i : Fin (n - u ⊓ n + 1), Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i + u ⊓ n : ℕ) : ℤ), 1⟩ n = u ⊓ n) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (u ⊓ n - 1), Fact (u ⊓ n - i - 1 + (i + 1 : ℕ) = u ⊓ n) := by
    intro i
    exact ⟨by omega⟩
  have : ∀ i : Fin (u ⊓ n - 1), Fact (Slice.length ⟨((i + n - u ⊓ n + 1 : ℕ) : ℤ), ((n : ℕ) : ℤ), 1⟩ n = u ⊓ n - i - 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : NeZero (u ⊓ n) := ⟨by omega⟩
  let z : ℝ* ^ [n, u ⊓ n] :=
    (Matrix.vstack
        ([i < n - u ⊓ n + 1] ((A : ℝ* ^ [n, n])[(i : ℕ), (i : ℕ):(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n - 1] (((A : ℝ* ^ [n, n])[(i + n - u ⊓ n + 1 : ℕ), (i + n - u ⊓ n + 1 : ℕ):(n : ℕ)] : Fin (u ⊓ n - i - 1) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*)) : ℝ* ^ [n, u ⊓ n]) - (([i < n] (A[i, i:n ⊓ (i + u)].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part 0 (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax.argmax₁ : Fin n → ℤ) - (id : Fin n → _)) =
    (z.argmax₁ : Fin n → ℤ) := by
-- proof
  intro hn hu h0 h1 h2 h3 _ z
  rw [← sub_zero (z.argmax₁ : Fin n → ℤ)]
  apply SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1 (A := A) (d := 0) _ (by omega) (by omega)
  intro i k
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h0.out]
  simp only [Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  prove_window_entry


-- created on 2022-01-03
