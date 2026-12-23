import Lemma.Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1
import Def.Matrix_Fin.FunctionFinS
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append
import Lemma.Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPart_Sub_10_InftyId.eq.SubAddArgmax₁_1Min
import Instance.CoeOut.FunctionFinS.FunctionFin_Int
import Lemma.Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPart_0Sub_1_InftyId.eq.Argmax₁
import Lemma.Vector.SubAdd_1Min.eq.Sub_SubMin
open List Matrix Vector
open scoped Matrix Transpose
set_option maxHeartbeats 950000


-- After reindexing the stacks, each entry is either padding or a slice of the original row.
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
  [NeZero (n : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : n > 0 := NeZero.pos n
  have : l > 0 := NeZero.pos l
  have : u > 0 := NeZero.pos u
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - i - 1 + (i : ℕ) = l ⊓ n - 1) := by
    intro i
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n = i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact (Slice.length ⟨((i + 1 : ℕ) : ℤ), ((i + l ⊓ n : ℕ) : ℤ), 1⟩ n = l ⊓ n - 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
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
  have : NeZero (l ⊓ n - 1 + u ⊓ n) := ⟨by omega⟩
  let z : ℝ* ^ [n, l ⊓ n - 1 + u ⊓ n] :=
    Matrix.hstack
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ ((A : ℝ* ^ [n, n])[(i : ℕ), (0 : ℕ):(i : ℕ)] : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A : ℝ* ^ [n, n])[(i + l ⊓ n : ℕ), (i + 1 : ℕ):(i + l ⊓ n : ℕ)] : Fin (l ⊓ n - 1) → ℝ*)) : ℝ* ^ [n, l ⊓ n - 1])
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A : ℝ* ^ [n, n])[(i : ℕ), (i : ℕ):(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A : ℝ* ^ [n, n])[(i + n - u ⊓ n : ℕ), (i + n - u ⊓ n : ℕ):(n : ℕ)] : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) : ℝ* ^ [n, u ⊓ n]) - (([i < n] (A[i, (i + 1 - l : ℕ):n ⊓ (i + u)].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax.argmax₁ : Fin n → ℤ) - (id : Fin n → _)) =
    (z.argmax₁ : Fin n → ℤ) + 1 - ((l ⊓ n : ℕ) : ℤ) := by
-- proof
  intro hn hl hu h0 h1 h2 h3 h4 h5 h6 h7 _ z
  rw [SubAdd_1Min.eq.Sub_SubMin (l := l)]
  apply SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1 (A := A) (d := l ⊓ n - 1) _ (by omega) (by omega)
  intro i k
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h0.out, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h4.out]
  simp only [Matrix.hstack, Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  prove_window_entry

@[path]
private lemma tf
  [NeZero (n : ℕ)] [NeZero (l : ℕ)] [NeZero (u : ℕ)]
-- given
  (A : ℝ ^ [n, n]) :
-- imply
  have : n > 0 := NeZero.pos n
  have : l > 0 := NeZero.pos l
  have : u > 0 := NeZero.pos u
  have : Fact (l ⊓ n - 1 + (n + 1 - l ⊓ n) = n) := ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (l ⊓ n - i - 1 + (i : ℕ) = l ⊓ n - 1) := by
    intro i
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i : ℕ) : ℤ), 1⟩ n = i) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (n + 1 - l ⊓ n), Fact (Slice.length ⟨((i : ℕ) : ℤ), ((i + l ⊓ n - 1 : ℕ) : ℤ), 1⟩ n = l ⊓ n - 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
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
  have : NeZero (l ⊓ n - 1 + u ⊓ n) := ⟨by omega⟩
  let z : ℝ* ^ [n, l ⊓ n - 1 + u ⊓ n] :=
    Matrix.hstack
      (Matrix.vstack
        ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ ((A : ℝ* ^ [n, n])[(i : ℕ), (0 : ℕ):(i : ℕ)] : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n + 1 - l ⊓ n] ((A : ℝ* ^ [n, n])[(i + l ⊓ n - 1 : ℕ), (i : ℕ):(i + l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ*)) : ℝ* ^ [n, l ⊓ n - 1])
      (Matrix.vstack
        ([i < n - u ⊓ n + 1] ((A : ℝ* ^ [n, n])[(i : ℕ), (i : ℕ):(i + u ⊓ n : ℕ)] : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n - 1] (((A : ℝ* ^ [n, n])[(i + n - u ⊓ n + 1 : ℕ), (i + n - u ⊓ n + 1 : ℕ):(n : ℕ)] : Fin (u ⊓ n - i - 1) → ℝ*) ++ -∞ * (1 : Fin (i + 1) → ℝ*) : Fin (u ⊓ n) → ℝ*)) : ℝ* ^ [n, u ⊓ n]) - (([i < n] (A[i, (i + 1 - l : ℕ):n ⊓ (i + u)].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax.argmax₁ : Fin n → ℤ) - (id : Fin n → _)) =
    (z.argmax₁ : Fin n → ℤ) + 1 - ((l ⊓ n : ℕ) : ℤ) := by
-- proof
  intro hn hl hu h0 h1 h2 h3 h4 h5 h6 h7 _ z
  rw [SubAdd_1Min.eq.Sub_SubMin (l := l)]
  apply SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1 (A := A) (d := l ⊓ n - 1) _ (by omega) (by omega)
  intro i k
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h0.out, CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h4.out]
  simp only [Matrix.hstack, Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  prove_window_entry

alias Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPart_Sub_1_Get.eq.SubAddArgmax₁_1Min.lower_triangle.tf := Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPart_Sub_10_InftyId.eq.SubAddArgmax₁_1Min.tf
alias Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPart_Sub_1_Get.eq.SubAddArgmax₁_1Min.upper_triangle.tf := Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPart_0Sub_1_InftyId.eq.Argmax₁.tf


-- created on 2022-01-03
-- updated on 2026-12-23
