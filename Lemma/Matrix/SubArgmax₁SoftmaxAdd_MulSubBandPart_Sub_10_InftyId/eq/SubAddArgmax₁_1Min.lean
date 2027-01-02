import Lemma.Matrix.SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1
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
    all_goals try erw [Vector.GetGet_Slice.eq.Get_Add.fun (a := 0)]
    all_goals try erw [LengthSlice.eq.SubMin _ _ 0]
    all_goals try rw [Vector.GetGet_Slice.eq.Get_Add.fun]
    all_goals try exact mul_one (-∞ : ℝ*)
    all_goals try rw [LengthSlice.eq.SubMin]
    all_goals try omega
    all_goals
      try simp only [Matrix.of_apply, Fin.val_cast]
      congr 2 <;> apply Fin.ext <;> simp <;> omega))

/-- The first maximizing key in a causal attention window has the same relative position after left padding and row normalization. -/
@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ (n × n)) :
-- imply
  have : n > 0 := NeZero.pos n
  have : l > 0 := NeZero.pos l
  have : Fact (l ⊓ n + (n - l ⊓ n) = n) := ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact (l ⊓ n - i - 1 + (i + 1 : ℕ) = l ⊓ n) := by
    intro i
    exact ⟨by omega⟩
  have : ∀ i : Fin (l ⊓ n), Fact (Slice.length ⟨((0 : ℕ) : ℤ), ((i + 1 : ℕ) : ℤ), 1⟩ n = i + 1) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : ∀ i : Fin (n - l ⊓ n), Fact (Slice.length ⟨((i + 1 : ℕ) : ℤ), ((i + l ⊓ n + 1 : ℕ) : ℤ), 1⟩ n = l ⊓ n) := by
    intro i
    rw [LengthSlice.eq.SubMin]
    exact ⟨by omega⟩
  have : NeZero (l ⊓ n) := ⟨by omega⟩
  let z : ℝ* ^ (n × l ⊓ n) :=
    (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ ((A : ℝ* ^ (n × n))[(i : ℕ), (0 : ℕ):(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
        ([i < n - l ⊓ n] ((A : ℝ* ^ (n × n))[(i + l ⊓ n : ℕ), (i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → ℝ*)) : ℝ* ^ (n × l ⊓ n)) - (([i < n] (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0) * ∞).softmax.argmax₁ : Fin n → ℤ) - (id : Fin n → _)) =
    (z.argmax₁ : Fin n → ℤ) + 1 - ((l ⊓ n : ℕ) : ℤ) := by
-- proof
  intro hn hl h0 h1 h2 h3 _ z
  rw [SubAdd_1Min.eq.Sub_SubMin (l := l)]
  apply SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1 (A := A) (d := l ⊓ n - 1) _ (by omega) (by omega)
  intro i k
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h0.out]
  simp only [Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  prove_window_entry

/-- Causal-window argmax after TensorFlow block softmax. Left padding by negative infinity preserves the first maximizing key. -/
@[path]
private lemma tf
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
-- given
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ* ^ (n × l ⊓ n) :=
    (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ (((A : ℝ* ^ (n × n))[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n + 1 - l ⊓ n] (((A : ℝ* ^ (n × n))[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ (n × l ⊓ n)) - (([i < n] (A[i, (i + 1 - l ⊓ n : ℕ):i + 1].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0) * ∞).softmax.argmax₁ : Fin n → ℤ) - (id : Fin n → _)) =
    (z.argmax₁ : Fin n → ℤ) + 1 - ((l ⊓ n : ℕ) : ℤ) := by
-- proof
  intro h0 h1 h2 h3 _ z
  have := NeZero.pos l
  have := NeZero.pos n
  rw [SubAdd_1Min.eq.Sub_SubMin (l := l)]
  apply SubArgmax₁SoftmaxAdd_MulSubBandPartGet1.eq.SubArgmax₁Sub.All_Eq_IteAndLe_AddValS_LtAddS.Eq_AddAdd_Min_Sub_1.Eq_Min_Sub_1 (A := A) (d := l ⊓ n - 1) _ (by omega) (by omega)
  intro i k
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h0.out]
  simp only [Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  prove_window_entry


-- created on 2022-01-03
-- updated on 2027-01-02
