import Def.Data.Tensor.Relu
import Def.Function.Type
import Def.Matrix_Fin.MatrixFin_FinAdd.Matrix_Fin
import Def.Matrix_Fin.MatrixFin_Fin.Matrix_Fin
import Instance.CoeDep.FunctionFin.Type.FunctionFin
import Instance.Coe.FunctionFin.FunctionFin1FunctionFin
import Instance.CoeDep.Matrix_Fin.Type.Matrix_Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.TypeStar
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Instance.GetElem.Matrix.Type.Function.Fun_True
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.HDiv.Matrix.Matrix.Matrix
import Instance.HDiv.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.LinearAlgebra.Matrix.IsClose
import Instance.Transpose.FunctionFin_Function.FunctionFin_Function
import Initialize.Tactic.Attr.Basic
import Lemma.Fin.SumFilter.eq.Sum
import Lemma.Hyperreal.XEq.of.Eq
import Lemma.List.LengthSlice.eq.SubMin
import Lemma.Matrix.CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
import Lemma.Matrix.Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyStack_Ite_DivExp_Sum_0
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyDivBandPartExp
import Lemma.Matrix.BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append
import Lemma.Set.In_Ioo.is.Lt.Lt
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice
import Notation.Transpose
import Mathlib.Tactic.Linarith
import Syntax.LinearAlgebra.Matrix.Notation
import Mathlib.Order.Interval.Set.Defs
import Instance.HSub.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.Transpose.Matrix.Matrix
import Lemma.Nat.EqAdd_Mul_DivSub1Sign_2
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Matrix Hyperreal List Vector Fin Set Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append
open scoped Matrix Transpose
set_option maxHeartbeats 800000


private lemma slice_exp_sum_eq {l u n : ℕ}
-- given
  (A : ℝ ^ [n, n]) (i : Fin n) :
-- imply
  (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum =
    ∑ t ∈ Finset.univ.filter
      (fun t : Fin n => ((i : ℤ) - (l : ℤ) < (t : ℤ) ∧ (t : ℤ) < (i : ℤ) + (u : ℤ))),
      Real.exp (A i t) := by
-- proof
  have hstart : (relu (i + 1 - l) : ℤ) = ((i.val + 1 - l : ℕ) : ℤ) := by
    unfold relu
    obtain h | h := le_total (i.val + 1) l
    ·
      have h0 : i.val + 1 - l = 0 := Nat.sub_eq_zero_of_le h
      rw [h0, Nat.cast_zero]
      apply max_eq_right
      omega
    ·
      have hnat : ((i.val + 1 - l : ℕ) : ℤ) = ((i.val : ℤ) + 1 - (l : ℤ)) := by
        rw [Nat.cast_sub h]
        norm_num
      rw [hnat]
      apply max_eq_left
      omega
  have hstop : ((n : ℤ) ⊓ ((i : ℤ) + (u : ℤ))) = ((n ⊓ (i.val + u) : ℕ) : ℤ) := by
    rw [Nat.cast_min, Nat.cast_add]
  have hs : (⟨relu (i + 1 - l), ((n : ℤ) ⊓ ((i : ℤ) + (u : ℤ))), 1⟩ : Slice) =
      ⟨((i.val + 1 - l : ℕ) : ℤ), ((n ⊓ (i.val + u) : ℕ) : ℤ), 1⟩ := by
    rw [hstart, hstop]
  have hsumsl := congrArg (fun s : Slice => (Function.exp (Function.getSliceFin A[i] s)).sum) hs
  rw [hsumsl]
  rw [Function.sum, finsum_eq_sum_of_fintype]
  simp only [Function.exp, Exp.exp]
  have hlen : Slice.length (⟨((i.val + 1 - l : ℕ) : ℤ), ((n ⊓ (i.val + u) : ℕ) : ℤ), 1⟩ : Slice) n =
      n ⊓ (i.val + u) - (i.val + 1 - l) := by
    simp only [LengthSlice.eq.SubMin]
    simp
  have hfilter :
    Finset.univ.filter (fun t : Fin n => ((i : ℤ) - (l : ℤ) < (t : ℤ) ∧ (t : ℤ) < (i : ℤ) + (u : ℤ))) =
      Finset.univ.filter (fun t : Fin n => ((i.val : ℤ) < (t.val : ℤ) + (l : ℤ) ∧ (t.val : ℤ) < (i.val : ℤ) + (u : ℤ))) := by
    congr 1
    funext t
    apply propext
    constructor <;> intro h <;> omega
  rw [hfilter, SumFilter.eq.Sum i l u (fun t => Real.exp (A i t))]
  apply Fintype.sum_equiv (finCongr hlen)
  intro x
  have hxlen : x.val < n ⊓ (i.val + u) - (i.val + 1 - l) := by
    simpa only [hlen] using x.isLt
  have hinf : n ⊓ (i.val + u) ⊓ n = n ⊓ (i.val + u) := by
    rw [inf_comm (a := n ⊓ (i.val + u)) (b := n), ← inf_assoc, inf_idem]
  have hx : x.val < n ⊓ (i.val + u) ⊓ n - (i.val + 1 - l) := by
    rwa [hinf]
  have hslice := Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun
    (m := n) (n := n ⊓ (i.val + u)) (j := (i.val + 1 - l))
    (i := (x : ℕ)) (α := ℝ) hx A[i]
  simp only [GetElem.getElem] at hslice ⊢
  rw [hslice]
  congr 1

/--
The band-masked softmax: the sliding-window local attention of BERT-style encoders and of modern
LLM decoders, a one-dimensional analogue of the local receptive field of a CNN. The band enters
the masked-softmax primitive as an additive negative-infinity mask (Vaswani et al.,
[Attention Is All You Need](https://arxiv.org/abs/1706.03762)); per-token local windows of this
shape are canonical sliding-window BERT (Beltagy et al.,
[Longformer](https://arxiv.org/abs/2004.05150)), computed here in the compact sliding-chunk form,
as well as the local/banded sparsity of sparse attention (Child et al.,
[Sparse Transformers](https://arxiv.org/abs/1904.10509); Zaheer et al.,
[BigBird](https://arxiv.org/abs/2007.14062)), and the sliding-window attention of modern
decoders (Jiang et al., [Mistral 7B](https://arxiv.org/abs/2310.06825)). Full bidirectional
attention (Devlin et al., [BERT](https://arxiv.org/abs/1810.04805)) is the baseline the
sliding-window variant departs from.

Each query attends to a window of nearby tokens. The four blocks store the normalized
weights by their offset from the query. Reassembling the blocks returns each weight to
its original column and fills positions outside the window with zeros. Clamping the
window at sequence boundaries accounts for the name `SlicedRelu` in the Python source.

The sibling `..._Stack_MulLogSumExp` lemmas in this folder state the same algorithm for
log-sum-exp weights, the numerically stable form.
-/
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
  let z : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n].exp : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n].exp : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
          ([i < l ⊓ n]
            (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
          ([i < n - l ⊓ n]
            ((0 : Fin (i + 1) → ℝ) ++ ((z[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) + (Matrix.vstack
            ([i < n - u ⊓ n]
              ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
            ([i < u ⊓ n]
              ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((z[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ) : Fin n → ℝ)) :
            ℝ ^ [n, n])) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z i j
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  have hD (r : Fin n) :
      Function.sum (Function.exp (Function.getSliceFin A[r]
          ⟨((r : ℕ) - (l - 1) : ℕ), (n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ), 1⟩)) =
        Function.sum (Function.exp (Function.getSliceFin A[r]
          ⟨relu ((r : ℤ) + 1 - l), ((n : ℤ) ⊓ ((r : ℤ) + u)), 1⟩)) := by
    have hstart : (((r : ℕ) - (l - 1) : ℕ) : ℤ) = relu ((r : ℤ) + 1 - l) := by
      unfold relu
      have hcast : (((r : ℕ) - (l - 1) : ℕ) : ℤ) = max ((r : ℤ) + 1 - l) 0 := by
        by_cases h : l ≤ (r : ℕ) + 1
        · have hnat : (r : ℕ) - (l - 1) = (r : ℕ) + 1 - l := by omega
          rw [hnat]
          have hle : l ≤ (r : ℕ) + 1 := h
          rw [Nat.cast_sub hle]
          have hle' : (l : ℤ) ≤ (r : ℤ) + 1 := by exact_mod_cast hle
          rw [max_eq_left (by omega)]
          push_cast
          ring
        · have h0 : (r : ℕ) - (l - 1) = 0 := by omega
          rw [h0, Nat.cast_zero]
          rw [max_eq_right]
          omega
      exact hcast
    have hstop : ((n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ) : ℤ) = (n : ℤ) ⊓ ((r : ℤ) + u) := by
      have hnat : (r : ℕ) + (u - 1) + 1 = (r : ℕ) + u := by omega
      rw [hnat, Nat.cast_min, Nat.cast_add]
    have hs : (⟨((r : ℕ) - (l - 1) : ℕ), (n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ), 1⟩ : Slice) =
        ⟨relu ((r : ℤ) + 1 - l), ((n : ℤ) ⊓ ((r : ℤ) + u)), 1⟩ := by
      rw [hstart, hstop]
    rw [hs]
  have hnew := XEqSoftmaxAdd_Mul_InftyDivBandPartExp (n := n) (l := l - 1) (u := u - 1) A
  refine (hnew i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  have hband := BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append (l := l) (u := u) A.exp
  rw [hband]
  conv_lhs => rw [AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add]
  rw [AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add (z := z)]
  simp only [Matrix.of_apply]
  dsimp only [z]
  simp only [HDiv.hDiv, Function.transpose, Transpose.transpose]
  simp only [Matrix.of_apply, GetElem.getElem]
  simp only [GetElem.getElem] at hD
  rw [← hD i]
  by_cases hb : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ))
  · simp only [hb, dite_true]
    rfl
  · simp only [hb, dite_false]
    exact zero_div _

set_option maxHeartbeats 800000


private lemma append_apply {a b : ℕ}
-- given
  (x : Fin a → ℝ) (y : Fin b → ℝ) (j : Fin (a + b)) :
-- imply
  (x ++ y) j = if h : j.val < a then x ⟨j.val, h⟩ else y ⟨j.val - a, by omega⟩ := by
-- proof
  obtain ⟨k, hk⟩ := j
  change Fin.append x y ⟨k, hk⟩ = _
  split
  ·
    rename_i h
    conv_lhs => rw [← Fin.castAdd_castLT b ⟨k, hk⟩ h, Fin.append_left]
    rfl
  ·
    rename_i h
    conv_lhs => rw [← Fin.natAdd_subNat_cast (i := ⟨k, hk⟩) (Nat.le_of_not_gt h), Fin.append_right]
    rfl

private lemma cast_apply {a b : ℕ}
-- given
  (e : (Fin a → ℝ) = (Fin b → ℝ)) (h : a = b) (x : Fin a → ℝ) (j : Fin b) :
-- imply
  cast e x j = x ⟨j.val, by omega⟩ := by
-- proof
  subst h
  rfl

private lemma slice_apply {a b n : ℕ}
-- given
  (x : Fin n → ℝ)
  (j : Fin (Slice.length ⟨(a : ℤ), (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨(a : ℤ), (b : ℤ), 1⟩ j = x ⟨a + j.val, by have hj := j.isLt; simp only [LengthSlice.eq.SubMin] at hj; omega⟩ := by
-- proof
  have hj := j.isLt
  simp only [LengthSlice.eq.SubMin] at hj
  exact Vector.GetGetSlice.eq.Get_Add.of.GtSubMin.fun hj x

private lemma slice_length_zero
-- given
  (b n : ℕ) :
-- imply
  Slice.length ⟨0, b, 1⟩ n = b ⊓ n - 0 :=
-- proof
  LengthSlice.eq.SubMin b n 0

private lemma slice_zero {b n : ℕ}
-- given
  (x : Fin n → ℝ)
  (j : Fin (Slice.length ⟨0, (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨0, (b : ℤ), 1⟩ j = x ⟨0 + j.val, by have hj := j.isLt; simp only [slice_length_zero] at hj; omega⟩ :=
-- proof
  slice_apply (a := 0) (b := b) x j

/--
The compact band has \(L\) slots before the diagonal and \(U\) after it.
Including the diagonal gives \(L+U+1\) columns. Pad missing columns with zero,
normalize each row, then add the strictly lower and upper blocks.

This is the TensorFlow-safe formulation of the band-masked softmax window: it
has the same window entries and row sums as the torch counterpart
`Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append`, and differs
only in the four-block row partition. With \(l' = l \sqcap n\) and
\(u' = u \sqcap n\), under \(l,u,n \ge 2\), the torch SlicedRelu partition keeps
the boundary rows \(l'-1\) and \(n-u'\) in the top blocks, so its bottom-left
stack has \(n-l'\) rows and its top-right stack has \(n-u'\) rows; each becomes
empty once the window saturates the sequence, \(l \ge n\) or \(u \ge n\) (for
example \(n=2\), \(l=u=2\) stacks two empty blocks). Stacking zero-shaped
tensors is a known TensorFlow limitation (`tf.stack` of an empty list fails,
graph-mode shape inference breaks on zero-sized dimensions, and XLA/TPU
require static non-zero shapes), whereas PyTorch supports empty tensors
natively. This `.tf` formulation instead assigns the boundary rows \(l'-1\) and
\(n-u'\) to the bottom blocks, giving the four stack heights \(l'-1\),
\(n-l'+1\), \(n-u'+1\), and \(u'-1\), all \(\ge 1\) for all \(l,u,n \ge 2\):
never empty, which is why it works in TensorFlow. Its window zero-pads are all
positive too; the only empty slice is the unavoidable left context at row
\(0\), which is concatenated after non-empty zero padding rather than stacked.
-/
@[path]
private lemma tf
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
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
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - 1 - i : ℕ) : ℤ),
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
      ((l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ) : ℤ), 1⟩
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
      Fact (n - (u ⊓ n - 1) + i + (u ⊓ n - 1 - i) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  let z : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n].exp : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n].exp : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((z[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) + (Matrix.vstack
        ([i < n - (u ⊓ n - 1)]
          ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([i < u ⊓ n - 1]
          ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n])) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z i j
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  have hD (r : Fin n) :
      Function.sum (Function.exp (Function.getSliceFin A[r]
          ⟨((r : ℕ) - (l - 1) : ℕ), (n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ), 1⟩)) =
        Function.sum (Function.exp (Function.getSliceFin A[r]
          ⟨relu ((r : ℤ) + 1 - l), ((n : ℤ) ⊓ ((r : ℤ) + u)), 1⟩)) := by
    have hstart : (((r : ℕ) - (l - 1) : ℕ) : ℤ) = relu ((r : ℤ) + 1 - l) := by
      unfold relu
      have hcast : (((r : ℕ) - (l - 1) : ℕ) : ℤ) = max ((r : ℤ) + 1 - l) 0 := by
        by_cases h : l ≤ (r : ℕ) + 1
        · have hnat : (r : ℕ) - (l - 1) = (r : ℕ) + 1 - l := by omega
          rw [hnat]
          have hle : l ≤ (r : ℕ) + 1 := h
          rw [Nat.cast_sub hle]
          have hle' : (l : ℤ) ≤ (r : ℤ) + 1 := by exact_mod_cast hle
          rw [max_eq_left (by omega)]
          push_cast
          ring
        · have h0 : (r : ℕ) - (l - 1) = 0 := by omega
          rw [h0, Nat.cast_zero]
          rw [max_eq_right]
          omega
      exact hcast
    have hstop : ((n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ) : ℤ) = (n : ℤ) ⊓ ((r : ℤ) + u) := by
      have hnat : (r : ℕ) + (u - 1) + 1 = (r : ℕ) + u := by omega
      rw [hnat, Nat.cast_min, Nat.cast_add]
    have hs : (⟨((r : ℕ) - (l - 1) : ℕ), (n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ), 1⟩ : Slice) =
        ⟨relu ((r : ℤ) + 1 - l), ((n : ℤ) ⊓ ((r : ℤ) + u)), 1⟩ := by
      rw [hstart, hstop]
    rw [hs]
  have hnew := XEqSoftmaxAdd_Mul_InftyDivBandPartExp (n := n) (l := l - 1) (u := u - 1) A
  refine (hnew i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  have hband := BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) A.exp
  rw [hband]
  conv_lhs => rw [← Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append.tf]
  rw [← Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append.tf (z := z)]
  simp only [Matrix.of_apply]
  dsimp only [z]
  simp only [HDiv.hDiv, Function.transpose, Transpose.transpose]
  simp only [Matrix.of_apply, GetElem.getElem]
  simp only [GetElem.getElem] at hD
  rw [← hD i]
  by_cases hb : (j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ))
  · simp only [hb, dite_true]
    rfl
  · simp only [hb, dite_false]
    exact zero_div _

private lemma logsumexp_cast_apply {a b : ℕ}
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


/-- Log-sum-exp form of the PyTorch block softmax.

Each finite window is stored as the score minus the log of the window's exp-sum, and the scatter applies exp to those slices. The resulting matrix is the division form [Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append). -/

@[path]
private lemma logsumexp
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
  let z : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1])
    - (([i < n] (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
          ([i < l ⊓ n]
            (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
          ([i < n - l ⊓ n]
            ((0 : Fin (i + 1) → ℝ) ++ ((z[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) + (Matrix.vstack
            ([i < n - u ⊓ n]
              ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ).exp ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
            ([i < u ⊓ n]
              ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((z[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ).exp : Fin n → ℝ)) :
            ℝ ^ [n, n]))
 := by
-- proof
  intro _ _ hfL1 hfL2 hfU1 hfU2 _ _ _ _ _ _ _ _ _ _ _ z i j
  have hspos (t : Fin n) : 0 < (A[t, relu (t + 1 - l): n ⊓ (t + u)].exp).sum := by
    let row : Fin n := t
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
  have hscalar {x c : ℝ} (hc : 0 < c) : Real.exp (x - c.log) = Real.exp x / c := by
    rw [Real.exp_sub, Real.exp_log hc]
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
  have hz : z = B - (([i < n] (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ := rfl
  have hmat :=
    XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append (l := l) (u := u) A
  refine (hmat i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  let zB : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n].exp : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n].exp : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1])
  let zH : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    zB / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  let w : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] := fun r c => Real.exp (z r c)
  let I : (ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) → ℝ ^ [n, n] := fun M =>
    [r < n] [c < n]
      if hb : (c : ℤ) ∈ Set.Ioo ((r : ℤ) - (l : ℤ)) ((r : ℤ) + (u : ℤ)) then
        M[r][l ⊓ n + (c : ℕ) - (r : ℕ) - 1]'(by simp only [Set.mem_Ioo] at hb; omega)
      else 0
  let Hleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < l ⊓ n]
        (((zH[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ) ++ ((zH[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ))
  let Hright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - u ⊓ n]
        ((0 : Fin i → ℝ) ++ ((zH[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([i < u ⊓ n]
        ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((zH[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ) : Fin n → ℝ))
  let Tleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < l ⊓ n]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - l ⊓ n]
        ((0 : Fin (i + 1) → ℝ) ++ ((z[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ).exp ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ))
  let Tright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - u ⊓ n]
        ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ).exp ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([i < u ⊓ n]
        ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((z[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ).exp : Fin n → ℝ))
  change ((Hleft + Hright : ℝ ^ [n, n]) i j) = ((Tleft + Tright : ℝ ^ [n, n]) i j)
  have hStackW :
      (Matrix.vstack
        ([i < l ⊓ n]
          (((w[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
        ([i < n - l ⊓ n]
          ((0 : Fin (i + 1) → ℝ) ++ ((w[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) + (Matrix.vstack
          ([i < n - u ⊓ n]
            ((0 : Fin i → ℝ) ++ ((w[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
          ([i < u ⊓ n]
            ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((w[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) = I w := by
    dsimp only [I]
    exact AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add (l := l) (u := u) (z := w)
  have hTw : Tleft + Tright =
      (Matrix.vstack
        ([i < l ⊓ n]
          (((w[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
        ([i < n - l ⊓ n]
          ((0 : Fin (i + 1) → ℝ) ++ ((w[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) + (Matrix.vstack
          ([i < n - u ⊓ n]
            ((0 : Fin i → ℝ) ++ ((w[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
          ([i < u ⊓ n]
            ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((w[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) := by
    have hslice {m width i : ℕ} {s : Slice}
        {h : s.length width = i}
        (M : Matrix (Fin m) (Fin width) ℝ) (row : Fin m) :
        Function.exp (cast (congrArg (fun k => Fin k → ℝ) h) (Function.getSliceFin (M row) s)) =
          cast (congrArg (fun k => Fin k → ℝ) h) (Function.getSliceFin (fun c => Real.exp (M row c)) s) := by
      funext j
      simp only [Function.exp, Exp.exp]
      rw [logsumexp_cast_apply (h := h), logsumexp_cast_apply (h := h)]
      simp only [Function.getSliceFin]
    apply Matrix.ext
    intro r c
    simp only [Matrix.add_apply]
    dsimp only [Tleft, Tright, w]
    repeat rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
      (Nat.add_sub_of_le (show l ⊓ n ≤ n from inf_le_right))]
    repeat rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
      (Nat.sub_add_cancel (show u ⊓ n ≤ n from inf_le_right))]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply, GetElem.getElem]
    by_cases hrL : r.val < l ⊓ n <;> by_cases hrU : r.val < n - u ⊓ n
    all_goals simp only [hrL, hrU, dite_true, dite_false]
    all_goals first
      | (simpa using hfL2.out)
      | (simpa using hfU1.out)
      | (simpa using (hfL1 ⟨r.val, hrL⟩).out)
      | (simpa using (hfU2 ⟨r.val - (n - u ⊓ n), by omega⟩).out)
      | erw [hslice (M := z)]
    all_goals first
      | (simpa using hfL2.out)
      | (simpa using hfU1.out)
      | (simpa using (hfL1 ⟨r.val, hrL⟩).out)
      | (simpa using (hfU2 ⟨r.val - (n - u ⊓ n), by omega⟩).out)
      | erw [hslice (M := z)]
    all_goals first
      | (simpa using hfL2.out)
      | (simpa using hfU1.out)
      | (simpa using (hfL1 ⟨r.val, hrL⟩).out)
      | (simpa using (hfU2 ⟨r.val - (n - u ⊓ n), by omega⟩).out)
  have hStackZ : Hleft + Hright = I zH := by
    dsimp only [Hleft, Hright, I]
    exact AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add (l := l) (u := u) (z := zH)
  have hI : I w = I zH := by
    apply Matrix.ext
    intro r c
    simp only [I, Matrix.of_apply]
    by_cases hb : (c : ℤ) ∈ Set.Ioo ((r : ℤ) - (l : ℤ)) ((r : ℤ) + (u : ℤ))
    · simp only [hb, dite_true]
      let q : Fin (l ⊓ n + u ⊓ n - 1) :=
        ⟨l ⊓ n + (c : ℕ) - (r : ℕ) - 1, by simp only [Set.mem_Ioo] at hb; omega⟩
      change w r q = zH r q
      have hband_entry (M : ℝ ^ [n, n]) :
          (M.band_part (l - 1) (u - 1)) r c = M r c := by
        have hc : -((l - 1 : ℕ) : ℤ) ≤ (c : ℤ) - (r : ℤ) ∧
            (c : ℤ) - (r : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
            ((1 : ℕ) : ℤ) ∣ (c : ℤ) - (r : ℤ) + ((l - 1 : ℕ) : ℤ) := by
          have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
          have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
          have hb' : (r : ℤ) - (l : ℤ) < (c : ℤ) ∧ (c : ℤ) < (r : ℤ) + (u : ℤ) :=
            (In_Ioo.is.Lt.Lt _ _).mp hb
          refine ⟨by omega, by omega, ?_⟩
          exact one_dvd _
        simp only [Matrix.band_part, Matrix.of_apply]
        rw [ite_eq_left hc]
      have hIB : I B r c = B r q := by
        dsimp only [I]
        simp only [Matrix.of_apply, hb, dite_true]
        rfl
      have hbandB := BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append (l := l) (u := u) A
      have hbandBeq : A.band_part (l - 1) (u - 1) = I B := by
        rw [hbandB]
        dsimp only [I]
        exact AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add (l := l) (u := u) (z := B)
      have hvalB : B r q = A r c := by
        have h1 := congrArg (fun M : ℝ ^ [n, n] => M r c) hbandBeq
        rw [← hIB, ← h1]
        exact hband_entry A
      have hIZ : I zB r c = zB r q := by
        dsimp only [I]
        simp only [Matrix.of_apply, hb, dite_true]
        rfl
      have hbandZ := BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append (l := l) (u := u) (A.exp)
      have hbandZeq : (A.exp).band_part (l - 1) (u - 1) = I zB := by
        rw [hbandZ]
        dsimp only [I]
        exact AddVstackSStack_Append_0Stack_Append.eq.Stack_IteIn_Ioo_Add (l := l) (u := u) (z := zB)
      have hvalZ : zB r q = Real.exp (A r c) := by
        have h1 := congrArg (fun M : ℝ ^ [n, n] => M r c) hbandZeq
        rw [← hIZ, ← h1]
        rw [hband_entry (A.exp)]
        simp only [Matrix.exp, Exp.exp]
      have hzq : z r q =
          B r q - (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum.log := by
        rw [hz]
        dsimp only [HSub.hSub]
        rfl
      have hwq : w r q =
          Real.exp (B r q - (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum.log) := by
        dsimp only [w]
        rw [hzq]
      have hzHq : zH r q =
          zB r q / (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum := by
        dsimp only [zH]
        rfl
      rw [hwq, hzHq, hvalB, hvalZ, hscalar (hspos r)]
    · simp only [hb, dite_false]
  rw [hStackZ, ← hI, ← hStackW, ← hTw]
/-- Log-sum-exp form of the TensorFlow block softmax.

The row partition matches [Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf): the boundary rows sit in the lower blocks, and exp is applied to each scattered finite slice. -/

@[path]
private lemma logsumexp_tf
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ [n, n]) :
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
  have : ∀ i : Fin (l ⊓ n - 1), Fact (Slice.length ⟨((l ⊓ n - 1 - i : ℕ) : ℤ),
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
      ((l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ) : ℤ), 1⟩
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
      Fact (n - (u ⊓ n - 1) + i + (u ⊓ n - 1 - i) = n) := by
    intro i
    refine ⟨?_⟩
    have hi := i.isLt
    have := inf_le_right (a := u) (b := n)
    omega
  let z : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1])
    - (([i < n] (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ [n, n]) + ((𝟙[n, n] : ℝ* ^ [n, n]).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ [n, n])) * ∞).softmax ≈
    ↑((Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((z[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ).exp ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ)) :
      ℝ ^ [n, n]) + (Matrix.vstack
        ([i < n - (u ⊓ n - 1)]
          ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ).exp ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([i < u ⊓ n - 1]
          ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ).exp : Fin n → ℝ)) :
        ℝ ^ [n, n])) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ hfL0 hfU0 hfL1 hfL2 hfU1 hfU2 _ _ _ _ z i j
  have hspos (t : Fin n) : 0 < (A[t, relu (t + 1 - l): n ⊓ (t + u)].exp).sum := by
    let row : Fin n := t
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
  have hscalar {x c : ℝ} (hc : 0 < c) : Real.exp (x - c.log) = Real.exp x / c := by
    rw [Real.exp_sub, Real.exp_log hc]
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
  have hz : z = B - (([i < n] (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ := rfl
  have hmat :=
    XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) A
  refine (hmat i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  let zB : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n].exp : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n].exp : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1])
  let zH : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    zB / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  let w : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] := fun r c => Real.exp (z r c)
  let I : (ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) → ℝ ^ [n, n] := fun M =>
    [r < n] [c < n]
      if hb : (c : ℤ) ∈ Set.Ioo ((r : ℤ) - (l : ℤ)) ((r : ℤ) + (u : ℤ)) then
        M[r][l ⊓ n + (c : ℕ) - (r : ℕ) - 1]'(by simp only [Set.mem_Ioo] at hb; omega)
      else 0
  let Hleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < l ⊓ n - 1]
        (((zH[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((zH[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ))
  let Hright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - (u ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((zH[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([i < u ⊓ n - 1]
        ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((zH[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ))
  let Tleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((z[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ).exp ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ))
  let Tright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - (u ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ).exp ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([i < u ⊓ n - 1]
        ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ).exp : Fin n → ℝ))
  change ((Hleft + Hright : ℝ ^ [n, n]) i j) = ((Tleft + Tright : ℝ ^ [n, n]) i j)
  have hStackW :
      (Matrix.vstack
        ([i < l ⊓ n - 1]
          (((w[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
        ([i < n - (l ⊓ n - 1)]
          ((0 : Fin i → ℝ) ++ ((w[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) + (Matrix.vstack
          ([i < n - (u ⊓ n - 1)]
            ((0 : Fin i → ℝ) ++ ((w[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
          ([i < u ⊓ n - 1]
            ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((w[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) = I w := by
    dsimp only [I]
    exact (Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) (z := w)).symm
  have hTw : Tleft + Tright =
      (Matrix.vstack
        ([i < l ⊓ n - 1]
          (((w[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
        ([i < n - (l ⊓ n - 1)]
          ((0 : Fin i → ℝ) ++ ((w[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ)) :
        ℝ ^ [n, n]) + (Matrix.vstack
          ([i < n - (u ⊓ n - 1)]
            ((0 : Fin i → ℝ) ++ ((w[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
          ([i < u ⊓ n - 1]
            ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((w[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
          ℝ ^ [n, n]) := by
    have hslice {m width i : ℕ} {s : Slice}
        {h : s.length width = i}
        (M : Matrix (Fin m) (Fin width) ℝ) (row : Fin m) :
        Function.exp (cast (congrArg (fun k => Fin k → ℝ) h) (Function.getSliceFin (M row) s)) =
          cast (congrArg (fun k => Fin k → ℝ) h) (Function.getSliceFin (fun c => Real.exp (M row c)) s) := by
      funext j
      simp only [Function.exp, Exp.exp]
      rw [logsumexp_cast_apply (h := h), logsumexp_cast_apply (h := h)]
      simp only [Function.getSliceFin]
    apply Matrix.ext
    intro r c
    simp only [Matrix.add_apply]
    dsimp only [Tleft, Tright, w]
    repeat rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hfL0.out]
    repeat rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq hfU0.out]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply, GetElem.getElem]
    by_cases hrL : r.val < l ⊓ n - 1 <;> by_cases hrU : r.val < n - (u ⊓ n - 1)
    all_goals simp only [hrL, hrU, dite_true, dite_false]
    all_goals first
      | (simpa using hfL2.out)
      | (simpa using hfU1.out)
      | (simpa using (hfL1 ⟨r.val, hrL⟩).out)
      | (simpa using (hfU2 ⟨r.val - (n - (u ⊓ n - 1)), by have := r.isLt; have := inf_le_right (a := u) (b := n); omega⟩).out)
      | erw [hslice (M := z)]
    all_goals first
      | (simpa using hfL2.out)
      | (simpa using hfU1.out)
      | (simpa using (hfL1 ⟨r.val, hrL⟩).out)
      | (simpa using (hfU2 ⟨r.val - (n - (u ⊓ n - 1)), by have := r.isLt; have := inf_le_right (a := u) (b := n); omega⟩).out)
      | erw [hslice (M := z)]
    all_goals first
      | (simpa using hfU1.out)
      | (simpa using (hfU2 ⟨r.val - (n - (u ⊓ n - 1)), by have := r.isLt; have := inf_le_right (a := u) (b := n); omega⟩).out)
  have hStackZ : Hleft + Hright = I zH := by
    dsimp only [Hleft, Hright, I]
    exact (Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) (z := zH)).symm
  have hI : I w = I zH := by
    apply Matrix.ext
    intro r c
    simp only [I, Matrix.of_apply]
    by_cases hb : (c : ℤ) ∈ Set.Ioo ((r : ℤ) - (l : ℤ)) ((r : ℤ) + (u : ℤ))
    · simp only [hb, dite_true]
      let q : Fin (l ⊓ n + u ⊓ n - 1) :=
        ⟨l ⊓ n + (c : ℕ) - (r : ℕ) - 1, by simp only [Set.mem_Ioo] at hb; omega⟩
      change w r q = zH r q
      have hband_entry (M : ℝ ^ [n, n]) :
          (M.band_part (l - 1) (u - 1)) r c = M r c := by
        have hc : -((l - 1 : ℕ) : ℤ) ≤ (c : ℤ) - (r : ℤ) ∧
            (c : ℤ) - (r : ℤ) ≤ ((u - 1 : ℕ) : ℤ) ∧
            ((1 : ℕ) : ℤ) ∣ (c : ℤ) - (r : ℤ) + ((l - 1 : ℕ) : ℤ) := by
          have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
          have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
          have hb' : (r : ℤ) - (l : ℤ) < (c : ℤ) ∧ (c : ℤ) < (r : ℤ) + (u : ℤ) :=
            (In_Ioo.is.Lt.Lt _ _).mp hb
          refine ⟨by omega, by omega, ?_⟩
          exact one_dvd _
        simp only [Matrix.band_part, Matrix.of_apply]
        rw [ite_eq_left hc]
      have hIB : I B r c = B r q := by
        dsimp only [I]
        simp only [Matrix.of_apply, hb, dite_true]
        rfl
      have hbandB := BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) A
      have hbandBeq : A.band_part (l - 1) (u - 1) = I B := by
        rw [hbandB]
        dsimp only [I]
        exact (Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) (z := B)).symm
      have hvalB : B r q = A r c := by
        have h1 := congrArg (fun M : ℝ ^ [n, n] => M r c) hbandBeq
        rw [← hIB, ← h1]
        exact hband_entry A
      have hIZ : I zB r c = zB r q := by
        dsimp only [I]
        simp only [Matrix.of_apply, hb, dite_true]
        rfl
      have hbandZ := BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) (A.exp)
      have hbandZeq : (A.exp).band_part (l - 1) (u - 1) = I zB := by
        rw [hbandZ]
        dsimp only [I]
        exact (Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) (z := zB)).symm
      have hvalZ : zB r q = Real.exp (A r c) := by
        have h1 := congrArg (fun M : ℝ ^ [n, n] => M r c) hbandZeq
        rw [← hIZ, ← h1]
        rw [hband_entry (A.exp)]
        simp only [Matrix.exp, Exp.exp]
      have hzq : z r q =
          B r q - (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum.log := by
        rw [hz]
        dsimp only [HSub.hSub]
        rfl
      have hwq : w r q =
          Real.exp (B r q - (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum.log) := by
        dsimp only [w]
        rw [hzq]
      have hzHq : zH r q =
          zB r q / (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum := by
        dsimp only [zH]
        rfl
      rw [hwq, hzHq, hvalB, hvalZ, hscalar (hspos r)]
    · simp only [hb, dite_false]
  rw [hStackZ, ← hI, ← hStackW, ← hTw]


-- created on 2022-01-02
-- updated on 2026-12-17
