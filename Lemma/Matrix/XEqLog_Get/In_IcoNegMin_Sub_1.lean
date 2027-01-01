import Lemma.Matrix.BandPart.eq.Stack_IteAnd_And_Dvd_AddSub
import Lemma.Matrix.XEqSoftmaxAdd_MulSubBandPart_Sub_10_InftyVstackStackS_Append
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyDivBandPartExp
import Lemma.Matrix.Lt0SumExpGet
import Lemma.Hyperreal.XEqCoeLog.of.XEqCoe.Ne_0
import Instance.Coe.Int.Nat
open Matrix Hyperreal List
open scoped Matrix Transpose
set_option maxHeartbeats 950000


private lemma log_entry
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
  {i : Fin n} {A : ℝ ^ (n × n)} {B : ℝ* ^ (n × l ⊓ n)}
-- given
  (h : Fin n → ℤ)
  (h₀ : h[i] ∈ Set.Ico (-(i ⊓ (l - 1) : ℤ)) 1)
  (h_B : ∀ r : Fin n, ∀ k : Fin (l ⊓ n), B r k =
    if h : l ⊓ n - 1 ≤ r.val + k.val ∧ r.val + k.val < n + (l ⊓ n - 1) then
      ↑(A r ⟨r.val + k.val - (l ⊓ n - 1), by omega⟩)
    else -∞) :
-- imply
  let z : ℝ* ^ (n × n) :=
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax
  let z' : ℝ* ^ (n × l ⊓ n) := B - (([i < n] (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  have : (((i : ℤ) + h[i] : ℤ) : ℕ) < n := by rw [Set.mem_Ico] at h₀; omega
  have : (((l ⊓ n : ℤ) + h[i] - 1 : ℤ) : ℕ) < l ⊓ n := by have := NeZero.pos l; rw [Set.mem_Ico] at h₀; omega
  Log.log z[i][(((i : ℤ) + h[i] : ℤ) : ℕ)] ≈ z'[i][(((l ⊓ n : ℤ) + h[i] - 1 : ℤ) : ℕ)] := by
-- proof
  intro z z' hj hq
  let j : Fin n := ⟨(((i : ℤ) + h[i] : ℤ) : ℕ), hj⟩
  let q : Fin (l ⊓ n) := ⟨(((l ⊓ n : ℤ) + h[i] - 1 : ℤ) : ℕ), hq⟩
  have := NeZero.pos l
  rw [Set.mem_Ico] at h₀
  have hj' : j.val = ((i : ℤ) + h[i]).toNat := rfl
  have hq' : q.val = ((l ⊓ n : ℤ) + h[i] - 1).toNat := rfl
  have hb : B i q = ↑(A i j) := by
    rw [h_B, dite_eq_left (by omega)]
    congr 2
    apply Fin.ext
    simp only
    omega
  have hkeep : (A.exp.band_part (l - 1) 0) i j = Real.exp (A i j) := by
    simp only [BandPart.eq.Stack_IteAnd_And_Dvd_AddSub, Matrix.of_apply, Nat.cast_one]
    rw [ite_eq_left ⟨by omega, by omega, one_dvd _⟩]
    rfl
  have hs : A[i][((i : ℕ) - (l - 1) : ℕ):(n ⊓ ((i : ℕ) + 0 + 1) : ℕ)].exp.sum =
      A[i, (i + 1 - l : ℕ):i + 1].exp.sum := by
    apply congrArg (fun s : Slice => (Function.exp (Function.getSliceFin A[i] s)).sum)
    congr 1 <;> omega
  have hp := A.Lt0SumExpGet (l := l) (u := 1) i
  rw [Nat.cast_one, inf_eq_right.mpr (show (i : ℤ) + 1 ≤ (n : ℤ) by omega)] at hp
  have he := XEqSoftmaxAdd_Mul_InftyDivBandPartExp (l := l - 1) (u := 0) A i j
  have hbr :
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) =
      ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0) * ∞) := by
    ext i j
    change (A : ℝ* ^ (n × n)) i j + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞ =
      (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  rw [← hbr] at he
  have hr : z i j ≈ ↑(Real.exp (A i j - A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log)) := by
    refine he.trans (XEq.of.Eq ?_)
    change Hyperreal.ofReal ((A.exp.band_part (l - 1) 0) i j / A[i][((i : ℕ) - (l - 1) : ℕ):(n ⊓ ((i : ℕ) + 0 + 1) : ℕ)].exp.sum) = _
    rw [hkeep, hs, Real.exp_sub, Real.exp_log hp]
  have hlog := XEqCoeLog.of.XEqCoe.Ne_0 (Real.exp_ne_zero _) hr
  rw [Real.log_exp, Hyperreal.coe_sub] at hlog
  change Log.log (z i j) ≈ B i q - (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*)
  rwa [hb]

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

/-- The log probability at a valid causal offset agrees with the compact block entry. The first stack includes the first full window. -/
@[path]
private lemma main
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
  {i : Fin n}
-- given
  (A : ℝ ^ (n × n))
  (h : Fin n → ℤ)
  (h₀ : h[i] ∈ Set.Ico (-(i ⊓ (l - 1) : ℤ)) 1) :
-- imply
  let z : ℝ* ^ (n × n) :=
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax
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
  let z' : ℝ* ^ (n × l ⊓ n) :=
    (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ ((A : ℝ* ^ (n × n))[(i : ℕ), (0 : ℕ):(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
        ([i < n - l ⊓ n] ((A : ℝ* ^ (n × n))[(i + l ⊓ n : ℕ), (i + 1 : ℕ):(i + l ⊓ n + 1 : ℕ)] : Fin (l ⊓ n) → ℝ*)) : ℝ* ^ (n × l ⊓ n)) - (([i < n] (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  have : (((i : ℤ) + h[i] : ℤ) : ℕ) < n := by rw [Set.mem_Ico] at h₀; omega
  have : (((l ⊓ n : ℤ) + h[i] - 1 : ℤ) : ℕ) < l ⊓ n := by have := NeZero.pos l; rw [Set.mem_Ico] at h₀; omega
  Log.log z[i][(((i : ℤ) + h[i] : ℤ) : ℕ)] ≈ z'[i][(((l ⊓ n : ℤ) + h[i] - 1 : ℤ) : ℕ)] := by
-- proof
  intro z hn hl h0 h1 h2 h3 z' hj hq
  apply log_entry (A := A) (l := l) h h₀
  intro r k
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h0.out]
  simp only [Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  prove_window_entry

/-- The TensorFlow layout places the first full window in the second stack. The same offset selects its log probability. -/
@[path]
private lemma tf
  [NeZero (n : ℕ)] [NeZero (l : ℕ)]
  {i : Fin n}
-- given
  (A : ℝ ^ (n × n))
  (h : Fin n → ℤ)
  (h₀ : h[i] ∈ Set.Ico (-(i ⊓ (l - 1) : ℤ)) 1) :
-- imply
  let z : ℝ* ^ (n × n) :=
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) 0 - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax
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
  let z' : ℝ* ^ (n × l ⊓ n) :=
    (Matrix.vstack
      ([i < l ⊓ n - 1] (-∞ * (1 : Fin (l ⊓ n - i - 1) → ℝ*) ++ (((A : ℝ* ^ (n × n))[(i : ℕ)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[:(i + 1 : ℕ)] : Fin (i + 1) → ℝ*) : Fin (l ⊓ n) → ℝ*))
      ([i < n + 1 - l ⊓ n] (((A : ℝ* ^ (n × n))[(i : ℕ) + l ⊓ n - 1]'(by have := i.isLt; have := NeZero.pos l; have := NeZero.pos n; omega))[i:(i + l ⊓ n : ℕ)] : Fin (l ⊓ n) → ℝ*)) :
      ℝ* ^ (n × l ⊓ n)) - (([i < n] (A[i, (i + 1 - l : ℕ):i + 1].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  have : (((i : ℤ) + h[i] : ℤ) : ℕ) < n := by rw [Set.mem_Ico] at h₀; omega
  have : (((l ⊓ n : ℤ) + h[i] - 1 : ℤ) : ℕ) < l ⊓ n := by have := NeZero.pos l; rw [Set.mem_Ico] at h₀; omega
  Log.log z[i][(((i : ℤ) + h[i] : ℤ) : ℕ)] ≈ z'[i][(((l ⊓ n : ℤ) + h[i] - 1 : ℤ) : ℕ)] := by
-- proof
  intro z h0 h1 h2 h3 z' hj hq
  apply log_entry (A := A) (l := l) h h₀
  have := NeZero.pos l
  have := NeZero.pos n
  intro r k
  rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq h0.out]
  simp only [Matrix.of_apply,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.vstack, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
  prove_window_entry


-- created on 2022-01-05
-- updated on 2027-01-01
