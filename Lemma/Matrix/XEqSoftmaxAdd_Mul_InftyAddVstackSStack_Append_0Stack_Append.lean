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

private lemma logsumexp_slice_length_zero
-- given
  (b n : ℕ) :
-- imply
  Slice.length ⟨0, b, 1⟩ n = b ⊓ n - 0 :=
-- proof
  LengthSlice.eq.SubMin b n 0


private lemma slice_length_add_one
-- given
  (n i u : ℕ) :
-- imply
  Slice.length ⟨(i : ℤ), (i : ℤ) + (u : ℤ) + 1, 1⟩ n =
    (i + u + 1) ⊓ n - i := by
-- proof
  have hstop : (i : ℤ) + (u : ℤ) + 1 = ((i + u + 1 : ℕ) : ℤ) := by simp
  rw [hstop]
  exact LengthSlice.eq.SubMin (i + u + 1) n i


private lemma matrix_logsumexp_cast_apply {n a b : ℕ}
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


private lemma logsumexp_append_apply {a b : ℕ}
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


private lemma logsumexp_slice_apply {a b n : ℕ}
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


private lemma slice_bound_add_one {i u n : ℕ}
-- given
  (j : Fin (Slice.length ⟨(i : ℤ), (i : ℤ) + (u : ℤ) + 1, 1⟩ n)) :
-- imply
  i + j.val < n := by
-- proof
  have hj : j.val < (i + u + 1) ⊓ n - i := by
    calc j.val < Slice.length ⟨(i : ℤ), (i : ℤ) + (u : ℤ) + 1, 1⟩ n := j.isLt
      _ = (i + u + 1) ⊓ n - i := slice_length_add_one n i u
  omega


private lemma logsumexp_slice_apply_add_one {i u n : ℕ}
-- given
  (x : Fin n → ℝ)
  (j : Fin (Slice.length ⟨(i : ℤ), (i : ℤ) + (u : ℤ) + 1, 1⟩ n)) :
-- imply
  x.getSliceFin ⟨(i : ℤ), (i : ℤ) + (u : ℤ) + 1, 1⟩ j =
    x ⟨i + j.val, slice_bound_add_one j⟩ := by
-- proof
  obtain ⟨k, hk⟩ := j
  unfold Function.getSliceFin Slice.indices
  apply congrArg x
  apply Fin.ext
  have h_nat : Slice.Add_Mul_DivSub1Sign_2 n (i : ℤ) = (i : ℤ) := by
    unfold Slice.Add_Mul_DivSub1Sign_2
    cases i <;> simp
  have := GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
    (a := (i : ℤ)) (b := (i : ℤ) + (u : ℤ) + 1) (d := 1) (N := n) (by decide)
    ⟨k, hk⟩
  simp only [h_nat, Int.toNat_natCast, Nat.one_mul] at this
  simp only [GetElem.getElem] at this ⊢
  simpa using this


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


private lemma logsumexp_slice_zero {b n : ℕ}
-- given
  (x : Fin n → ℝ)
  (j : Fin (Slice.length ⟨0, (b : ℤ), 1⟩ n)) :
-- imply
  x.getSliceFin ⟨0, (b : ℤ), 1⟩ j =
    x ⟨0 + j.val, by have hj := j.isLt; simp only [logsumexp_slice_length_zero] at hj; omega⟩ :=
-- proof
  logsumexp_slice_apply (a := 0) (b := b) x j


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
  let L := l ⊓ n
  let U := u ⊓ n
  let z : ℝ ^ [n, L + U - 1] :=
    (Matrix.hstack (m := n) (n := L - 1)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (L - 1) → ℝ))
        ([i < n - L] (A[i + L, i + 1:i + L] : Fin (L - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - U] (A[i, i:i + U] : Fin U → ℝ))
        ([i < U] ((A[i + n - U, i + n - U:n] : Fin (U - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin U → ℝ)) :
        ℝ ^ [n, U]) :
      ℝ ^ [n, L + U - 1])
    - (([i < n] (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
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
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ L U z i j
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
  let B0 : ℝ ^ [n, L + U - 1] :=
    (Matrix.hstack (m := n) (n := L - 1)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - 1 - i) → ℝ) ++ (A[i, :i] : Fin i → ℝ) : Fin (L - 1) → ℝ))
        ([i < n - L] (A[i + L, i + 1:i + L] : Fin (L - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - U] (A[i, i:i + U] : Fin U → ℝ))
        ([i < U] ((A[i + n - U, i + n - U:n] : Fin (U - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin U → ℝ)) :
        ℝ ^ [n, U]) :
      ℝ ^ [n, L + U - 1])
  have hz_eq : z = B0 - (([i < n] (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ := rfl
  have hB0 (r : Fin n) (c : Fin (L + U - 1)) :
      B0 r c =
        if h : L - 1 ≤ r.val + c.val ∧ r.val + c.val - (L - 1) < n then
          A r ⟨r.val + c.val - (L - 1), h.2⟩
        else
          0 := by
    dsimp only [B0]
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
    rw [matrix_logsumexp_cast_apply (hab := hW)]
    simp only [Matrix.of_apply]
    have hsub : ∀ a b : ℕ, Sub.sub a b = a - b := fun _ _ => rfl
    have hadd : ∀ a b : ℕ, Add.add a b = a + b := fun _ _ => rfl
    by_cases hcL : c.val < L - 1
    · simp only [dite_eq_left hcL]
      by_cases hrL : r.val < L
      · simp only [dite_eq_left hrL]
        by_cases hc0 : c.val < L - 1 - r.val
        · have hfalse : ¬ (L - 1 ≤ r.val + c.val ∧ r.val + c.val - (L - 1) < n) := by omega
          simp only [dite_eq_right hfalse]
          rw [logsumexp_cast_apply (h := by omega)]
          simp only [logsumexp_append_apply, Fin.val_cast]
          simp only [dite_eq_left hc0]
          rfl
        · have hle : L - 1 ≤ r.val + c.val := by omega
          have hlt : r.val + c.val - (L - 1) < n := by omega
          simp only [hle, hlt, and_self, dite_true]
          rw [logsumexp_cast_apply (h := by omega)]
          simp only [logsumexp_append_apply, Fin.val_cast]
          simp only [dite_eq_right hc0]
          rw [logsumexp_cast_apply (h := by
            rw [logsumexp_slice_length_zero]
            have := r.isLt
            dsimp only [L] at *
            omega)]
          rw [logsumexp_slice_zero]
          apply congrArg (A r)
          apply Fin.ext
          simp only [Fin.val_mk, Fin.val_cast, hsub, hadd]
          omega
      · simp only [dite_eq_right hrL]
        have hrsub : r.val - L + L = r.val := by omega
        simp only [hrsub]
        have hle : L - 1 ≤ r.val + c.val := by omega
        have hlt : r.val + c.val - (L - 1) < n := by omega
        simp only [hle, hlt, and_self, dite_true]
        rw [logsumexp_cast_apply (h := by
          simp only [Fin.val_cast, Fin.val_mk]
          rw [intCast_add_one, ← Nat.cast_add, hrsub]
          simp only [LengthSlice.eq.SubMin]
          rw [Nat.min_eq_left (by omega)]
          have := r.isLt
          dsimp only [L] at *
          omega)]
        simp only [Function.getSliceFin]
        apply congrArg (A r)
        apply Fin.ext
        rw [index_val]
        simp only [Fin.val_mk, Fin.val_cast]
        rw [intCast_add_one, Nat.EqAdd_Mul_DivSub1Sign_2]
        simp only [Int.toNat_natCast, Fin.val_mk, Fin.val_cast, hsub, hadd]
        omega
    · simp only [dite_eq_right hcL]
      by_cases hrU : r.val < n - U
      · simp only [dite_eq_left hrU]
        have hle : L - 1 ≤ r.val + c.val := by omega
        have hlt : r.val + c.val - (L - 1) < n := by omega
        simp only [hle, hlt, and_self, dite_true]
        rw [logsumexp_cast_apply (h := by
          simp only [Fin.val_cast, Fin.val_mk]
          rw [← Nat.cast_add]
          simp only [LengthSlice.eq.SubMin]
          rw [Nat.min_eq_left (by omega)]
          omega)]
        simp only [Function.getSliceFin]
        apply congrArg (A r)
        apply Fin.ext
        rw [index_val]
        simp only [Fin.val_mk, Fin.val_cast]
        rw [Nat.EqAdd_Mul_DivSub1Sign_2]
        simp only [Int.toNat_natCast, Fin.val_mk, Fin.val_cast, hsub, hadd]
        omega
      · simp only [dite_eq_right hrU]
        have hrsub2 : r.val - (n - U) + n - U = r.val := by omega
        simp only [hrsub2]
        rw [logsumexp_cast_apply (h := by
          have := r.isLt
          omega)]
        simp only [logsumexp_append_apply, Fin.val_cast]
        by_cases hcond : c.val - (L - 1) < U - (r.val - (n - U))
        · have hle : L - 1 ≤ r.val + c.val := by omega
          have hlt : r.val + c.val - (L - 1) < n := by omega
          simp only [dite_eq_left hcond, hle, hlt, and_self, dite_true]
          rw [logsumexp_cast_apply (h := by
            simp only [Fin.val_cast, Fin.val_mk]
            have hstart : ((↑(r.val - (n - U)) : ℤ) + ↑n - ↑U) = (r.val : ℤ) := by
              dsimp only [U]
              have := r.isLt
              omega
            rw [hstart]
            simp only [LengthSlice.eq.SubMin]
            have hUn : U ≤ n := by dsimp only [U]; exact inf_le_right
            have := r.isLt
            omega)]
          simp only [Function.getSliceFin]
          apply congrArg (A r)
          apply Fin.ext
          rw [index_val]
          simp only [Fin.val_mk, Fin.val_cast]
          have hstart : ((↑(r.val - (n - U)) : ℤ) + ↑n - ↑U) = (r.val : ℤ) := by
            dsimp only [U]
            have := r.isLt
            omega
          rw [hstart, Nat.EqAdd_Mul_DivSub1Sign_2]
          simp only [Int.toNat_natCast, Fin.val_mk, Fin.val_cast, hsub, hadd]
          omega
        · have hfalse : ¬ (L - 1 ≤ r.val + c.val ∧ r.val + c.val - (L - 1) < n) := by omega
          simp only [dite_eq_right hcond, dite_eq_right hfalse]
          rfl
  have hz (r : Fin n) (c : Fin (L + U - 1)) :
      z r c =
        (if h : L - 1 ≤ r.val + c.val ∧ r.val + c.val - (L - 1) < n then
          A r ⟨r.val + c.val - (L - 1), h.2⟩
        else
          0) -
        ((A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum).log := by
    rw [hz_eq]
    dsimp only [HSub.hSub]
    rw [hB0]
    rfl
  have hblock {k : ℕ} (v : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
      (v - c.log).exp = v.exp / c := by
    funext t
    simp only [Function.exp, Exp.exp]
    rw [show (v - c.log) t = v t - c.log by rfl]
    rw [Real.exp_sub, Real.exp_log hc]
    rfl
  have hscalar {x c : ℝ} (hc : 0 < c) : Real.exp (x - c.log) = Real.exp x / c := by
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
    zB / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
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
    all_goals rw [matrix_logsumexp_cast_apply (hab := hW)]
    all_goals simp only [Matrix.of_apply]
    all_goals split_ifs <;> try omega
    all_goals try simp
      (disch := first | omega | simp only [logsumexp_slice_length_zero, LengthSlice.eq.SubMin]; omega)
      [Function.exp, Exp.exp, -Int.natCast_add, logsumexp_cast_apply, logsumexp_append_apply, logsumexp_slice_apply]
    all_goals (try split_ifs) <;> try omega
    all_goals try simp
      (disch := first | omega | simp only [logsumexp_slice_length_zero, LengthSlice.eq.SubMin, Fin.val_cast]; omega)
      [Function.exp, Exp.exp, -Int.natCast_add, logsumexp_cast_apply, logsumexp_slice_apply, logsumexp_slice_zero, Fin.val_cast, GetElem.getElem]
    all_goals try rw [logsumexp_cast_apply (h := by
      first | omega | simp only [logsumexp_slice_length_zero, LengthSlice.eq.SubMin]; omega)]
    all_goals try dsimp only [HSub.hSub]
    all_goals try rw [logsumexp_cast_apply (h := by
      first | omega | simp only [logsumexp_slice_length_zero, LengthSlice.eq.SubMin]; omega)]
    all_goals try rw [logsumexp_slice_zero]
    all_goals try rw [logsumexp_slice_apply]
    all_goals try rw [logsumexp_cast_apply (h := Fact.out)]
    all_goals try rw [logsumexp_cast_apply (h := by
      first | omega | simp only [logsumexp_slice_length_zero, LengthSlice.eq.SubMin]; omega)]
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

  have hzH (r : Fin n) (c : Fin (L + U - 1)) :
      zH r c =
        if h : L - 1 ≤ r.val + c.val ∧ r.val + c.val - (L - 1) < n then
          Real.exp (A r ⟨r.val + c.val - (L - 1), h.2⟩) /
            (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum
        else
          0 := by
    have hdiv (M : ℝ ^ [n, L + U - 1]) :
        (M / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r c =
          M r c / (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum := by
      rfl
    dsimp only [zH]
    rw [hdiv]
    rw [hzB]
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
    have hlogsumexp_slice_zero :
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
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      by_cases hc : c.val < r.val
      · simp only [dite_eq_left hc]
        simp only [Function.exp, Exp.exp]
        rw [logsumexp_cast_apply (h := hslice_pos ⟨r.val, hrL⟩)]
        rw [logsumexp_cast_apply (h := hslice_pos ⟨r.val, hrL⟩)]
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
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      have hrsub : r.val - L + L = r.val := by omega
      have hrcond : r.val - L + 1 + (L - 1) = r.val := by omega
      by_cases hc1 : c.val < r.val - L + 1
      · have hcr : c.val < r.val := by omega
        simp only [hrcond, dite_eq_left hcr, dite_eq_left hc1]
      · by_cases hcr : c.val < r.val
        · simp only [hrcond, dite_eq_left hcr, dite_eq_right hc1]
          simp only [hrsub]
          rw [logsumexp_cast_apply (h := hlogsumexp_slice_zero)]
          simp only [Function.exp, Exp.exp]
          rw [logsumexp_cast_apply (h := hlogsumexp_slice_zero)]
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
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      by_cases hc : c.val < r.val
      · have hcrU : c.val < r.val + U := by omega
        simp only [dite_eq_left hcrU, dite_eq_left hc]
      · by_cases hcrU : c.val < r.val + U
        · simp only [dite_eq_left hcrU, dite_eq_right hc]
          rw [logsumexp_cast_apply (h := hslice_U)]
          simp only [Function.exp, Exp.exp]
          rw [logsumexp_cast_apply (h := hslice_U)]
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
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      have hrsub : r.val - (n - U) + n - U = r.val := by omega
      by_cases hc : c.val < r.val
      · simp only [hrsub, dite_eq_left hc]
      · simp only [hrsub, dite_eq_right hc]
        let q : Fin U := ⟨r.val - (n - U), by omega⟩
        rw [logsumexp_cast_apply (h := hslice_Usub q)]
        simp only [Function.exp, Exp.exp]
        rw [logsumexp_cast_apply (h := hslice_Usub q)]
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
private lemma logsumexp_tf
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
    rw [logsumexp_slice_length_zero]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin (n - L), Fact (Slice.length ⟨i.val, ↑(i.val + L), 1⟩ n = L) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [LengthSlice.eq.SubMin]
    dsimp only [L, U] at *
    omega
  have : ∀ i : Fin (n - U), Fact (Slice.length ⟨(i : ℤ), (i : ℤ) + (U : ℤ) + 1, 1⟩ n = U + 1) := by
    intro i
    have hi := i.isLt
    refine ⟨?_⟩
    rw [slice_length_add_one]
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
    rw [logsumexp_slice_length_zero]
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
  let z : ℝ ^ [n, L + U + 1] :=
    (Matrix.hstack (m := n) (n := L)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - i) → ℝ) ++ (A[i, 0:i] : Fin i → ℝ) : Fin L → ℝ))
        ([i < n - L] (A[i + L, i:(i + L : ℕ)] : Fin L → ℝ)))
      (Matrix.vstack
        ([i < n - U] (A[i, i:i + U + 1] : Fin (U + 1) → ℝ))
        ([i < U] ((A[n - U + i, (n - U + i : ℕ):n] : Fin (U - i) → ℝ) ++ (0 : Fin (i + 1) → ℝ) : Fin (U + 1) → ℝ)) :
        ℝ ^ [n, U + 1]))
    - (([i < n] (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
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
  intro L U _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z i j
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
  have hblock {k : ℕ} (v : Fin k → ℝ) {c : ℝ} (hc : 0 < c) :
      (v - c.log).exp = v.exp / c := by
    funext t
    simp only [Function.exp, Exp.exp]
    rw [show (v - c.log) t = v t - c.log by rfl]
    rw [Real.exp_sub, Real.exp_log hc]
    rfl
  have hscalar {x c : ℝ} (hc : 0 < c) : Real.exp (x - c.log) = Real.exp x / c := by
    rw [Real.exp_sub, Real.exp_log hc]
  let zB : ℝ ^ [n, L + U + 1] :=
    (Matrix.hstack (m := n) (n := L)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - i) → ℝ) ++ (A[i, 0:i].exp : Fin i → ℝ) : Fin L → ℝ))
        ([i < n - L] (A[i + L, i:(i + L : ℕ)].exp : Fin L → ℝ)))
      (Matrix.vstack
        ([i < n - U] (A[i, i:i + U + 1].exp : Fin (U + 1) → ℝ))
        ([i < U] ((A[n - U + i, (n - U + i : ℕ):n].exp : Fin (U - i) → ℝ) ++ (0 : Fin (i + 1) → ℝ) : Fin (U + 1) → ℝ)) :
        ℝ ^ [n, U + 1]))
  let zH : ℝ ^ [n, L + U + 1] :=
    zB / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  have hzB (r : Fin n) (c : Fin (L + U + 1)) :
      zB r c =
        if h : L ≤ r.val + c.val ∧ r.val + c.val - L < n then
          Real.exp (A r ⟨r.val + c.val - L, h.2⟩)
        else 0 := by
    dsimp only [zB]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.add_sub_of_le (show L ≤ n by unfold L; omega)),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.sub_add_cancel (show U ≤ n by have := r.isLt; unfold U; omega))]
    simp only [
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
      Equiv.refl_apply]
    split_ifs <;> try omega
    all_goals try simp (disch := first | omega | simp only [logsumexp_slice_length_zero, slice_length_add_one, LengthSlice.eq.SubMin]; omega) [-Int.natCast_add, logsumexp_cast_apply, logsumexp_append_apply, Function.exp, logsumexp_slice_apply]
    all_goals (try split_ifs) <;> try omega
    all_goals try simp (disch := first | omega | simp only [logsumexp_slice_length_zero, slice_length_add_one, LengthSlice.eq.SubMin, Fin.val_cast]; omega) [-Int.natCast_add, logsumexp_cast_apply, Function.exp, logsumexp_slice_apply, Fin.val_cast, GetElem.getElem]
    all_goals
      apply congrArg Real.exp
      try rw [logsumexp_slice_apply_add_one]
      try rw [logsumexp_slice_zero]
      congr 1
      apply Fin.ext
      simp
      omega
  have hzH (r : Fin n) (c : Fin (L + U + 1)) :
      zH r c =
        if h : L ≤ r.val + c.val ∧ r.val + c.val - L < n then
          Real.exp (A r ⟨r.val + c.val - L, h.2⟩) /
            (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum
        else 0 := by
    have hdiv (M : ℝ ^ [n, L + U + 1]) :
        (M / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r c =
          M r c / (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum := by
      rfl
    dsimp only [zH]
    rw [hdiv]
    rw [hzB]
    split_ifs with h
    · rfl
    · rw [zero_div]
  let B0 : ℝ ^ [n, L + U + 1] :=
    (Matrix.hstack (m := n) (n := L)
      (Matrix.vstack
        ([i < L] ((0 : Fin (L - i) → ℝ) ++ (A[i, 0:i] : Fin i → ℝ) : Fin L → ℝ))
        ([i < n - L] (A[i + L, i:(i + L : ℕ)] : Fin L → ℝ)))
      (Matrix.vstack
        ([i < n - U] (A[i, i:i + U + 1] : Fin (U + 1) → ℝ))
        ([i < U] ((A[n - U + i, (n - U + i : ℕ):n] : Fin (U - i) → ℝ) ++ (0 : Fin (i + 1) → ℝ) : Fin (U + 1) → ℝ)) :
        ℝ ^ [n, U + 1]))
  have hz_eq : z = B0 - (([i < n] (((A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum).log) : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ := rfl
  have hB0 (r : Fin n) (c : Fin (L + U + 1)) :
      B0 r c =
        if h : L ≤ r.val + c.val ∧ r.val + c.val - L < n then
          A r ⟨r.val + c.val - L, h.2⟩
        else 0 := by
    dsimp only [B0]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.add_sub_of_le (show L ≤ n by unfold L; omega)),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq
        (Nat.sub_add_cancel (show U ≤ n by have := r.isLt; unfold U; omega))]
    simp only [
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
      Equiv.refl_apply]
    have hsub : ∀ a b : ℕ, Sub.sub a b = a - b := fun _ _ => rfl
    have hadd : ∀ a b : ℕ, Add.add a b = a + b := fun _ _ => rfl
    by_cases hcL : c.val < L
    · simp only [dite_eq_left hcL]
      by_cases hrL : r.val < L
      · simp only [dite_eq_left hrL]
        by_cases hc0 : c.val < L - r.val
        · have hfalse : ¬ (L ≤ r.val + c.val ∧ r.val + c.val - L < n) := by omega
          simp only [dite_eq_right hfalse]
          rw [logsumexp_cast_apply (h := by omega)]
          simp only [logsumexp_append_apply, Fin.val_cast]
          simp only [dite_eq_left hc0]
          rfl
        · have hle : L ≤ r.val + c.val := by omega
          have hlt : r.val + c.val - L < n := by omega
          simp only [hle, hlt, and_self, dite_true]
          rw [logsumexp_cast_apply (h := by omega)]
          simp only [logsumexp_append_apply, Fin.val_cast]
          simp only [dite_eq_right hc0]
          rw [logsumexp_cast_apply (h := by
            rw [logsumexp_slice_length_zero]
            have := r.isLt
            omega)]
          rw [logsumexp_slice_zero]
          apply congrArg (A r)
          apply Fin.ext
          simp only [Fin.val_mk, Fin.val_cast, hsub, hadd]
          omega
      · simp only [dite_eq_right hrL]
        have hrsub : r.val - L + L = r.val := by omega
        simp only [hrsub]
        have hle : L ≤ r.val + c.val := by omega
        have hlt : r.val + c.val - L < n := by omega
        simp only [hle, hlt, and_self, dite_true]
        rw [logsumexp_cast_apply (h := by
          simp only [LengthSlice.eq.SubMin]
          have := r.isLt
          omega)]
        rw [logsumexp_slice_apply]
        apply congrArg (A r)
        apply Fin.ext
        simp only [Fin.val_mk, Fin.val_cast, hsub, hadd]
        omega
    · simp only [dite_eq_right hcL]
      by_cases hrU : r.val < n - U
      · simp only [dite_eq_left hrU]
        have hle : L ≤ r.val + c.val := by omega
        have hlt : r.val + c.val - L < n := by omega
        simp only [hle, hlt, and_self, dite_true]
        rw [logsumexp_cast_apply (h := by
          simp only [slice_length_add_one, LengthSlice.eq.SubMin, Fin.val_cast, Fin.val_mk]
          rw [Nat.min_eq_left (by omega)]
          omega)]
        rw [logsumexp_slice_apply_add_one]
        apply congrArg (A r)
        apply Fin.ext
        simp only [Fin.val_mk, Fin.val_cast, hsub, hadd]
        omega
      · simp only [dite_eq_right hrU]
        have hrsub2 : n - U + (r.val - (n - U)) = r.val := by omega
        simp only [hrsub2]
        rw [logsumexp_cast_apply (h := by
          have := r.isLt
          omega)]
        simp only [logsumexp_append_apply, Fin.val_cast]
        by_cases hcond : c.val - L < U - (r.val - (n - U))
        · have hle : L ≤ r.val + c.val := by omega
          have hlt : r.val + c.val - L < n := by omega
          simp only [dite_eq_left hcond, hle, hlt, and_self, dite_true]
          rw [logsumexp_cast_apply (h := by
            simp only [LengthSlice.eq.SubMin, Fin.val_cast, Fin.val_mk]
            have := r.isLt
            omega)]
          rw [logsumexp_slice_apply]
          apply congrArg (A r)
          apply Fin.ext
          simp only [Fin.val_mk, Fin.val_cast, hsub, hadd]
          omega
        · have hfalse : ¬ (L ≤ r.val + c.val ∧ r.val + c.val - L < n) := by omega
          simp only [dite_eq_right hcond, dite_eq_right hfalse]
          rfl
  have hz (r : Fin n) (c : Fin (L + U + 1)) :
      z r c =
        (if h : L ≤ r.val + c.val ∧ r.val + c.val - L < n then
          A r ⟨r.val + c.val - L, h.2⟩
        else 0) -
        ((A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum).log := by
    rw [hz_eq]
    dsimp only [HSub.hSub]
    rw [hB0]
    rfl
  have hmat :=
    XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf (l := l) (u := u) A
  refine (hmat i j).trans (XEq.of.Eq ?_)
  apply congrArg Hyperreal.ofReal
  let Hleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < L]
        (((zH[i]'(by unfold L at *; omega))[(L - i : ℕ):L] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - L]
        ((0 : Fin i → ℝ) ++ ((zH[i + L]'(by omega))[0:L] : Fin L → ℝ) ++ (0 : Fin (n - i - L) → ℝ) : Fin n → ℝ))
  let Hright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - U]
        ((0 : Fin i → ℝ) ++ ((zH[i]'(by omega))[L:(L + U + 1 : ℕ)] : Fin (U + 1) → ℝ) ++ (0 : Fin (n - i - U - 1) → ℝ) : Fin n → ℝ))
      ([i < U]
        ((0 : Fin (n - U + i) → ℝ) ++ ((zH[n - U + i]'(by unfold U at *; omega))[L:(L + U - i : ℕ)] : Fin (U - i) → ℝ) : Fin n → ℝ))
  let Tleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < L] (((z[i]'(by unfold L at *; omega))[(L - i : ℕ):L] : Fin i → ℝ).exp ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - L] ((0 : Fin i → ℝ) ++ ((z[i + L]'(by omega))[0:L] : Fin L → ℝ).exp ++ (0 : Fin (n - i - L) → ℝ) : Fin n → ℝ))
  let Tright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - U] ((0 : Fin i → ℝ) ++ ((z[i]'(by omega))[L:(L + U + 1 : ℕ)] : Fin (U + 1) → ℝ).exp ++ (0 : Fin (n - i - U - 1) → ℝ) : Fin n → ℝ))
      ([i < U] ((0 : Fin (n - U + i) → ℝ) ++ ((z[n - U + i]'(by unfold U at *; omega))[L:(L + U - i : ℕ)] : Fin (U - i) → ℝ).exp : Fin n → ℝ))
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
  let zN : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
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
  let zB_N : ℝ ^ [n, l ⊓ n + u ⊓ n - 1] :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n].exp : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n].exp : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ [n, u ⊓ n]) :
      ℝ ^ [n, l ⊓ n + u ⊓ n - 1])
  have hzB_N (r : Fin n) (c : Fin (l ⊓ n + u ⊓ n - 1)) :
    zB_N r c =
      if h : l ⊓ n - 1 ≤ r.val + c.val ∧ r.val + c.val - (l ⊓ n - 1) < n then
        Real.exp (A r ⟨r.val + c.val - (l ⊓ n - 1), h.2⟩)
      else
        0 := by
    dsimp only [zB_N]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le inf_le_right),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel inf_le_right)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm,
      Equiv.refl_apply]
    have hW : l ⊓ n - 1 + u ⊓ n = l ⊓ n + u ⊓ n - 1 := by
      exact Fact.out
    rw [matrix_logsumexp_cast_apply (hab := hW)]
    simp only [Matrix.of_apply]
    have hsub : ∀ a b : ℕ, Sub.sub a b = a - b := fun _ _ => rfl
    have hadd : ∀ a b : ℕ, Add.add a b = a + b := fun _ _ => rfl
    if hcL : c.val < l ⊓ n - 1 then
      simp only [dite_eq_left hcL]
      if hrL : r.val < l ⊓ n then
        simp only [dite_eq_left hrL]
        if hc0 : c.val < l ⊓ n - 1 - r.val then
          have hfalse : ¬ (l ⊓ n - 1 ≤ r.val + c.val ∧ r.val + c.val - (l ⊓ n - 1) < n) := by omega
          simp only [dite_eq_right hfalse]
          rw [logsumexp_cast_apply (h := by omega)]
          simp only [logsumexp_append_apply, Fin.val_cast]
          simp only [dite_eq_left hc0]
          rfl
        else
          have hle : l ⊓ n - 1 ≤ r.val + c.val := by omega
          have hlt : r.val + c.val - (l ⊓ n - 1) < n := by omega
          simp only [hle, hlt, and_self, dite_true]
          rw [logsumexp_cast_apply (h := by omega)]
          simp only [logsumexp_append_apply, Fin.val_cast]
          simp only [dite_eq_right hc0]
          rw [logsumexp_cast_apply (h := by
            rw [logsumexp_slice_length_zero]
            have := r.isLt
            omega)]
          simp only [Function.exp, Exp.exp]
          rw [logsumexp_slice_zero]
          apply congrArg Real.exp
          apply congrArg A[r]
          apply Fin.ext
          simp only [Fin.val_mk, Fin.val_cast, hsub, hadd]
          omega
      else
        simp only [dite_eq_right hrL]
        have hrsub : r.val - l ⊓ n + l ⊓ n = r.val := by omega
        simp only [hrsub]
        have hle : l ⊓ n - 1 ≤ r.val + c.val := by omega
        have hlt : r.val + c.val - (l ⊓ n - 1) < n := by omega
        simp only [hle, hlt, and_self, dite_true]
        rw [logsumexp_cast_apply (h := by
          simp only [Fin.val_cast, Fin.val_mk]
          rw [intCast_add_one, ← Nat.cast_add, hrsub]
          simp only [LengthSlice.eq.SubMin]
          rw [Nat.min_eq_left (by omega)]
          have := r.isLt
          omega)]
        simp only [Function.getSliceFin]
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        rw [index_val]
        simp only [Fin.val_mk, Fin.val_cast]
        rw [intCast_add_one, Nat.EqAdd_Mul_DivSub1Sign_2]
        simp only [Int.toNat_natCast, Fin.val_mk, Fin.val_cast, hsub, hadd]
        omega
    else
      simp only [dite_eq_right hcL]
      if hrU : r.val < n - u ⊓ n then
        simp only [dite_eq_left hrU]
        have hle : l ⊓ n - 1 ≤ r.val + c.val := by omega
        have hlt : r.val + c.val - (l ⊓ n - 1) < n := by omega
        simp only [hle, hlt, and_self, dite_true]
        rw [logsumexp_cast_apply (h := by
          simp only [Fin.val_cast, Fin.val_mk]
          rw [← Nat.cast_add]
          simp only [LengthSlice.eq.SubMin]
          rw [Nat.min_eq_left (by omega)]
          omega)]
        simp only [Function.getSliceFin]
        apply congrArg Real.exp
        apply congrArg A[r]
        apply Fin.ext
        rw [index_val]
        simp only [Fin.val_mk, Fin.val_cast]
        rw [Nat.EqAdd_Mul_DivSub1Sign_2]
        simp only [Int.toNat_natCast, Fin.val_mk, Fin.val_cast, hsub, hadd]
        omega
      else
        simp only [dite_eq_right hrU]
        have hrsub2 : r.val - (n - u ⊓ n) + n - u ⊓ n = r.val := by omega
        simp only [hrsub2]
        rw [logsumexp_cast_apply (h := by
          have := r.isLt
          omega)]
        simp only [logsumexp_append_apply, Fin.val_cast]
        if hcond : c.val - (l ⊓ n - 1) < u ⊓ n - (r.val - (n - u ⊓ n)) then
          have hle : l ⊓ n - 1 ≤ r.val + c.val := by omega
          have hlt : r.val + c.val - (l ⊓ n - 1) < n := by omega
          simp only [dite_eq_left hcond, hle, hlt, and_self, dite_true]
          rw [logsumexp_cast_apply (h := by
            simp only [Fin.val_cast, Fin.val_mk]
            have hstart : ((↑(r.val - (n - u ⊓ n)) : ℤ) + ↑n - ↑(u ⊓ n)) = (r.val : ℤ) := by
              have := r.isLt
              omega
            rw [hstart]
            simp only [LengthSlice.eq.SubMin]
            have hUn : u ⊓ n ≤ n := inf_le_right
            have := r.isLt
            omega)]
          simp only [Function.getSliceFin]
          apply congrArg Real.exp
          apply congrArg A[r]
          apply Fin.ext
          rw [index_val]
          simp only [Fin.val_mk, Fin.val_cast]
          have hstart : ((↑(r.val - (n - u ⊓ n)) : ℤ) + ↑n - ↑(u ⊓ n)) = (r.val : ℤ) := by
            have := r.isLt
            omega
          rw [hstart, Nat.EqAdd_Mul_DivSub1Sign_2]
          simp only [Int.toNat_natCast, Fin.val_mk, Fin.val_cast, hsub, hadd]
          omega
        else
          have hfalse : ¬ (l ⊓ n - 1 ≤ r.val + c.val ∧ r.val + c.val - (l ⊓ n - 1) < n) := by omega
          simp only [dite_eq_right hcond, dite_eq_right hfalse]
          rfl
  have hzN (r : Fin n) (c : Fin (l ⊓ n + u ⊓ n - 1)) :
    zN r c =
      if h : L ≤ r.val + c.val ∧ r.val + c.val - L < n then
        Real.exp (A r ⟨r.val + c.val - L, h.2⟩) / (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum
      else 0 := by
    have hdiv (M : ℝ ^ [n, l ⊓ n + u ⊓ n - 1]) :
      (M / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ) r c =
        M r c / (A[r, relu (r + 1 - l): n ⊓ (r + u)].exp).sum := by
      rfl
    have hzN_eq : zN = zB_N / (([i < n] (A[i, relu (i + 1 - l): n ⊓ (i + u)].exp).sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ := rfl
    rw [hzN_eq, hdiv, hzB_N]
    split_ifs with h
    · rfl
    · rw [zero_div]
  let HNleft : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < l ⊓ n - 1]
        (((zN[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((zN[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ))
  let HNright : ℝ ^ [n, n] :=
    Matrix.vstack
      ([i < n - (u ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((zN[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
      ([i < u ⊓ n - 1]
        ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((zN[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ))
  change ((HNleft + HNright : ℝ ^ [n, n]) i j) = ((Tleft + Tright : ℝ ^ [n, n]) i j)
  rw [Matrix.add_apply, Matrix.add_apply]
  clear_value zN zH z
  have hTL : Hleft = Tleft := by
    apply Matrix.ext
    intro r c
    have hr := r.isLt
    have hLn : L ≤ n := by unfold L; omega
    have hUn : U ≤ n := by unfold U; omega
    have hcast_fin {a b : ℕ} (h : a = b) (x : Fin a) :
        Fin.cast h x = ⟨x.val, by omega⟩ := by
      ext; simp
    have hslice_pos (q : Fin L) :
        (⟨↑(L - q.val), ↑L, 1⟩ : Slice).length (L + U + 1) = q.val := by
      rw [LengthSlice.eq.SubMin]
      have := q.isLt
      omega
    have hlogsumexp_slice_zero_L :
        (⟨0, ↑L, 1⟩ : Slice).length (L + U + 1) = L := by
      rw [logsumexp_slice_length_zero]
      omega
    simp only [Hleft, Tleft]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le hLn)]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le hLn)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      hcast_fin, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply]
    by_cases hrL : r.val < L
    · simp only [dite_eq_left hrL]
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      by_cases hc : c.val < r.val
      · simp only [dite_eq_left hc]
        simp only [Function.exp, Exp.exp]
        rw [logsumexp_cast_apply (h := hslice_pos ⟨r.val, hrL⟩)]
        rw [logsumexp_cast_apply (h := hslice_pos ⟨r.val, hrL⟩)]
        simp only [Function.getSliceFin, GetElem.getElem]
        rw [hzH]
        rw [hz]
        rw [index_val]
        have hidx : (Slice.Add_Mul_DivSub1Sign_2 (L + U + 1) (↑(L - r.val) : ℤ)).toNat = L - r.val := by
          rw [Nat.EqAdd_Mul_DivSub1Sign_2]
          simp
        have hcol : r.val + (L - r.val + c.val) - L = c.val := by omega
        have hle : L ≤ r.val + (L - r.val + c.val) := by omega
        have hlt : r.val + (L - r.val + c.val) - L < n := by omega
        simp only [hidx]
        simp only [hcol, hle, hlt, and_self, dite_true]
        simp only [c.isLt, true_and, dite_true]
        rw [hscalar (hspos r)]
      · simp only [dite_eq_right hc]
    · simp only [dite_eq_right hrL]
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      have hrsub : r.val - L + L = r.val := by omega
      by_cases hc0 : c.val < r.val - L
      · have hcr : c.val < r.val := by omega
        simp only [hrsub, dite_eq_left hcr, dite_eq_left hc0]
      · by_cases hcr : c.val < r.val
        · simp only [hrsub, dite_eq_left hcr, dite_eq_right hc0]
          rw [logsumexp_cast_apply (h := hlogsumexp_slice_zero_L)]
          simp only [Function.exp, Exp.exp]
          rw [logsumexp_cast_apply (h := hlogsumexp_slice_zero_L)]
          simp only [Function.getSliceFin, GetElem.getElem]
          rw [hzH]
          rw [hz]
          rw [index_val]
          have hidx0 : (Slice.Add_Mul_DivSub1Sign_2 (L + U + 1) (0 : ℤ)).toNat = 0 := by
            unfold Slice.Add_Mul_DivSub1Sign_2
            simp
          have hcol : r.val + (c.val - (r.val - L)) - L = c.val := by omega
          have hle : L ≤ r.val + (c.val - (r.val - L)) := by omega
          have hlt : r.val + (c.val - (r.val - L)) - L < n := by omega
          simp only [hidx0, _root_.zero_add]
          simp only [hcol, hle, hlt, and_self, dite_true]
          simp only [c.isLt, true_and, dite_true]
          rw [hscalar (hspos r)]
        · simp only [hrsub, dite_eq_right hcr]
  have hTR : Hright = Tright := by
    apply Matrix.ext
    intro r c
    have hr := r.isLt
    have hLn : L ≤ n := by unfold L; omega
    have hUn : U ≤ n := by unfold U; omega
    have hcast_fin {a b : ℕ} (h : a = b) (x : Fin a) :
        Fin.cast h x = ⟨x.val, by omega⟩ := by
      ext; simp
    have hslice_Utop :
        (⟨↑L, ↑(L + U + 1), 1⟩ : Slice).length (L + U + 1) = U + 1 := by
      rw [LengthSlice.eq.SubMin]
      omega
    have hslice_Usub (q : Fin U) :
        (⟨↑L, ↑(L + U - q.val), 1⟩ : Slice).length (L + U + 1) = U - q.val := by
      rw [LengthSlice.eq.SubMin]
      have := q.isLt
      omega
    simp only [Hright, Tright]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hUn)]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hUn)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      hcast_fin, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply]
    by_cases hrU : r.val < n - U
    · simp only [dite_eq_left hrU]
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      by_cases hc : c.val < r.val
      · have hcrU : c.val < r.val + (U + 1) := by omega
        simp only [dite_eq_left hcrU, dite_eq_left hc]
      · by_cases hcrU : c.val < r.val + (U + 1)
        · simp only [dite_eq_left hcrU, dite_eq_right hc]
          rw [logsumexp_cast_apply (h := hslice_Utop)]
          simp only [Function.exp, Exp.exp]
          rw [logsumexp_cast_apply (h := hslice_Utop)]
          simp only [Function.getSliceFin, GetElem.getElem]
          rw [hzH]
          rw [hz]
          rw [index_val]
          have hidx : (Slice.Add_Mul_DivSub1Sign_2 (L + U + 1) (L : ℤ)).toNat = L := by
            rw [Nat.EqAdd_Mul_DivSub1Sign_2]
            simp
          have hcol : r.val + (L + (c.val - r.val)) - L = c.val := by omega
          have hle : L ≤ r.val + (L + (c.val - r.val)) := by omega
          have hlt : r.val + (L + (c.val - r.val)) - L < n := by omega
          simp only [hidx, Fin.val_mk]
          simp only [hcol, hle, hlt, and_self, dite_true]
          simp only [c.isLt, true_and, dite_true]
          rw [hscalar (hspos r)]
        · simp only [dite_eq_right hcrU]
    · simp only [dite_eq_right hrU]
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      have hrsub : n - U + (r.val - (n - U)) = r.val := by omega
      simp only [hrsub]
      by_cases hc : c.val < r.val
      · simp only [dite_eq_left hc]
      · simp only [dite_eq_right hc]
        let q : Fin U := ⟨r.val - (n - U), by omega⟩
        rw [logsumexp_cast_apply (h := hslice_Usub q)]
        simp only [Function.exp, Exp.exp]
        rw [logsumexp_cast_apply (h := hslice_Usub q)]
        simp only [Function.getSliceFin, GetElem.getElem]
        rw [hzH]
        rw [hz]
        rw [index_val]
        have hidx : (Slice.Add_Mul_DivSub1Sign_2 (L + U + 1) (L : ℤ)).toNat = L := by
          rw [Nat.EqAdd_Mul_DivSub1Sign_2]
          simp
        have hcol : r.val + (L + (c.val - r.val)) - L = c.val := by omega
        have hle : L ≤ r.val + (L + (c.val - r.val)) := by omega
        have hlt : r.val + (L + (c.val - r.val)) - L < n := by omega
        simp only [hidx, Fin.val_mk]
        simp only [hcol, hle, hlt, and_self, dite_true]
        simp only [c.isLt, true_and, dite_true]
        rw [hscalar (hspos r)]
  have hHNL : HNleft = Hleft := by
    apply Matrix.ext
    intro r c
    have hr := r.isLt
    have hLn : L ≤ n := by unfold L; omega
    have hUn : U ≤ n := by unfold U; omega
    have hcast_fin {a b : ℕ} (h : a = b) (x : Fin a) :
      Fin.cast h x = ⟨x.val, by omega⟩ := by
      ext; simp
    simp only [HNleft, Hleft]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le hLn)]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le hLn)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      hcast_fin, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply]
    have hslice_pos (q : Fin L) :
      (⟨↑(L - q.val), ↑L, 1⟩ : Slice).length (L + U + 1) = q.val := by
      rw [LengthSlice.eq.SubMin]
      have := q.isLt
      omega
    have hslice_posN (q : Fin (l ⊓ n - 1)) :
      (⟨↑(l ⊓ n - 1 - q.val), ↑(l ⊓ n - 1), 1⟩ : Slice).length (l ⊓ n + u ⊓ n - 1) = q.val := by
      rw [LengthSlice.eq.SubMin]
      have := q.isLt
      omega
    if hrL : r.val < L then
      have hrLn : r.val < l ⊓ n - 1 := by unfold L at hrL; exact hrL
      simp only [dite_eq_left hrLn, dite_eq_left hrL]
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      if hc : c.val < r.val then
        simp only [dite_eq_left hc]
        rw [logsumexp_cast_apply (h := hslice_posN ⟨r.val, hrLn⟩)]
        rw [logsumexp_cast_apply (h := hslice_pos ⟨r.val, hrL⟩)]
        simp only [Function.getSliceFin, GetElem.getElem]
        conv_lhs =>
          rw [hzN]
          rw [index_val]
        conv_rhs =>
          rw [hzH]
          rw [index_val]
        have hidxN : (Slice.Add_Mul_DivSub1Sign_2 (l ⊓ n + u ⊓ n - 1) (↑(l ⊓ n - 1 - r.val) : ℤ)).toNat = l ⊓ n - 1 - r.val := by
          rw [Nat.EqAdd_Mul_DivSub1Sign_2]
          simp
        have hidx : (Slice.Add_Mul_DivSub1Sign_2 (L + U + 1) (↑(L - r.val) : ℤ)).toNat = L - r.val := by
          rw [Nat.EqAdd_Mul_DivSub1Sign_2]
          simp
        have hcol : r.val + (l ⊓ n - 1 - r.val + c.val) - L = c.val := by omega
        have hcol' : r.val + (L - r.val + c.val) - L = c.val := by omega
        have hle : L ≤ r.val + (l ⊓ n - 1 - r.val + c.val) := by omega
        have hle' : L ≤ r.val + (L - r.val + c.val) := by omega
        have hlt : r.val + (l ⊓ n - 1 - r.val + c.val) - L < n := by omega
        have hlt' : r.val + (L - r.val + c.val) - L < n := by omega
        simp only [hidxN, hidx, hcol, hcol', hle, hle']
      else
        simp only [dite_eq_right hc]
    else
      have hrLn : ¬ r.val < l ⊓ n - 1 := by unfold L at hrL; exact hrL
      simp only [dite_eq_right hrLn, dite_eq_right hrL]
      rw [logsumexp_cast_apply (h := by omega)]
      rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      have hrsubN : r.val - (l ⊓ n - 1) + (l ⊓ n - 1) = r.val := by omega
      have hrsub : r.val - L + L = r.val := by omega
      have hslice_zero_LN : (⟨0, ↑(l ⊓ n - 1), 1⟩ : Slice).length (l ⊓ n + u ⊓ n - 1) = l ⊓ n - 1 := by
        rw [logsumexp_slice_length_zero]
        have hu := NeZero.ne u
        have := inf_le_right (a := u) (b := n)
        have hu1 := Nat.one_le_iff_ne_zero.mpr hu
        omega
      have hslice_zero_L : (⟨0, ↑L, 1⟩ : Slice).length (L + U + 1) = L := by
        rw [logsumexp_slice_length_zero]
        have hu := NeZero.ne u
        have := inf_le_right (a := u) (b := n)
        have hu1 := Nat.one_le_iff_ne_zero.mpr hu
        unfold L U
        omega
      if hc0 : c.val < r.val - L then
        have hc0N : c.val < r.val - (l ⊓ n - 1) := by omega
        have hcr : c.val < r.val := by omega
        simp only [hrsubN, hrsub, dite_eq_left hcr, dite_eq_left hc0, dite_eq_left hc0N]
      else
        have hc0N : ¬ c.val < r.val - (l ⊓ n - 1) := by omega
        if hcr : c.val < r.val then
          simp only [hrsubN, hrsub, dite_eq_left hcr, dite_eq_right hc0, dite_eq_right hc0N]
          rw [logsumexp_cast_apply (h := hslice_zero_LN)]
          rw [logsumexp_cast_apply (h := hslice_zero_L)]
          simp only [Function.getSliceFin, GetElem.getElem]
          conv_lhs =>
            rw [hzN]
            rw [index_val]
          conv_rhs =>
            rw [hzH]
            rw [index_val]
          have hidx0N : (Slice.Add_Mul_DivSub1Sign_2 (l ⊓ n + u ⊓ n - 1) (0 : ℤ)).toNat = 0 := by
            unfold Slice.Add_Mul_DivSub1Sign_2
            simp
          have hidx0 : (Slice.Add_Mul_DivSub1Sign_2 (L + U + 1) (0 : ℤ)).toNat = 0 := by
            unfold Slice.Add_Mul_DivSub1Sign_2
            simp
          have hcol : r.val + (c.val - (r.val - (l ⊓ n - 1))) - L = c.val := by omega
          have hcol' : r.val + (c.val - (r.val - L)) - L = c.val := by omega
          have hle : L ≤ r.val + (c.val - (r.val - (l ⊓ n - 1))) := by omega
          have hle' : L ≤ r.val + (c.val - (r.val - L)) := by omega
          have hlt : r.val + (c.val - (r.val - (l ⊓ n - 1))) - L < n := by omega
          have hlt' : r.val + (c.val - (r.val - L)) - L < n := by omega
          simp only [hidx0N, hidx0, _root_.zero_add, hcol, hcol', hle, hle']
        else
          simp only [hrsubN, hrsub, dite_eq_right hcr]
          rfl
  have hHNR : HNright = Hright := by
    apply Matrix.ext
    intro r c
    have hr := r.isLt
    have hLn : L ≤ n := by unfold L; omega
    have hUn : U ≤ n := by unfold U; omega
    have hcast_fin {a b : ℕ} (h : a = b) (x : Fin a) :
      Fin.cast h x = ⟨x.val, by omega⟩ := by
      ext; simp
    have hU1 : U + 1 = u ⊓ n := by
      unfold U
      have hu0 : 0 < u := Nat.pos_of_ne_zero (NeZero.ne u)
      have hmin : 0 < u ⊓ n := lt_min hu0 (by omega)
      omega
    have hslice_topN :
      (⟨↑(l ⊓ n - 1), ↑(l ⊓ n + u ⊓ n - 1), 1⟩ : Slice).length (l ⊓ n + u ⊓ n - 1) = u ⊓ n := by
      rw [LengthSlice.eq.SubMin]
      have hl0 : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
      have hlmin : 0 < l ⊓ n := lt_min hl0 (by omega)
      omega
    have hslice_topOld :
      (⟨↑L, ↑(L + U + 1), 1⟩ : Slice).length (L + U + 1) = U + 1 := by
      rw [LengthSlice.eq.SubMin]
      omega
    have hslice_subN (q : Fin (u ⊓ n - 1)) :
      (⟨↑(l ⊓ n - 1), ↑(l ⊓ n + u ⊓ n - 1 - (q.val + 1)), 1⟩ : Slice).length
        (l ⊓ n + u ⊓ n - 1) = u ⊓ n - 1 - q.val := by
      rw [LengthSlice.eq.SubMin]
      have hq := q.isLt
      have hl0 : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
      have hlmin : 0 < l ⊓ n := lt_min hl0 (by omega)
      have hle : l ⊓ n + u ⊓ n - 1 - (q.val + 1) ≤ l ⊓ n + u ⊓ n - 1 := Nat.sub_le _ _
      rw [Nat.min_eq_left hle]
      omega
    have hslice_subOld (q : Fin U) :
      (⟨↑L, ↑(L + U - q.val), 1⟩ : Slice).length (L + U + 1) = U - q.val := by
      rw [LengthSlice.eq.SubMin]
      have := q.isLt
      omega
    simp only [HNright, Hright]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hUn)]
    rw [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel hUn)]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
      hcast_fin, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply]
    if hrU : r.val < n - U then
      have hrUn : r.val < n - (u ⊓ n - 1) := by unfold U at hrU; exact hrU
      simp only [dite_eq_left hrUn, dite_eq_left hrU]
      rw [logsumexp_cast_apply (h := by omega)]
      conv_rhs => rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      if hc : c.val < r.val then
        have hcr : c.val < r.val + u ⊓ n := by omega
        have hcrH : c.val < r.val + (U + 1) := by omega
        simp only [dite_eq_left hcr, dite_eq_left hcrH, dite_eq_left hc]
      else
        if hcr : c.val < r.val + u ⊓ n then
          have hcrH : c.val < r.val + (U + 1) := by omega
          simp only [dite_eq_left hcr, dite_eq_left hcrH, dite_eq_right hc]
          rw [logsumexp_cast_apply (h := hslice_topN)]
          conv_rhs => rw [logsumexp_cast_apply (h := hslice_topOld)]
          simp only [Function.getSliceFin, GetElem.getElem]
          conv_lhs =>
            rw [hzN]
            rw [index_val]
          conv_rhs =>
            rw [hzH]
            rw [index_val]
          have hidxN :
            (Slice.Add_Mul_DivSub1Sign_2 (l ⊓ n + u ⊓ n - 1) ((l ⊓ n - 1 : ℕ) : ℤ)).toNat = l ⊓ n - 1 := by
            rw [Nat.EqAdd_Mul_DivSub1Sign_2]
            simp
          have hidx :
            (Slice.Add_Mul_DivSub1Sign_2 (L + U + 1) (L : ℤ)).toNat = L := by
            rw [Nat.EqAdd_Mul_DivSub1Sign_2]
            simp
          have hcol : r.val + (l ⊓ n - 1 + (c.val - r.val)) - L = c.val := by omega
          have hcol' : r.val + (L + (c.val - r.val)) - L = c.val := by omega
          have hle : L ≤ r.val + (l ⊓ n - 1 + (c.val - r.val)) := by omega
          have hle' : L ≤ r.val + (L + (c.val - r.val)) := by omega
          have hlt : r.val + (l ⊓ n - 1 + (c.val - r.val)) - L < n := by omega
          have hlt' : r.val + (L + (c.val - r.val)) - L < n := by omega
          simp only [hidxN, hidx, hcol, hcol', hle, hle']
        else
          have hcrH : ¬ c.val < r.val + (U + 1) := by omega
          simp only [dite_eq_right hcr, dite_eq_right hcrH]
          rfl
    else
      have hrUn : ¬ r.val < n - (u ⊓ n - 1) := by unfold U at hrU; exact hrU
      simp only [dite_eq_right hrUn, dite_eq_right hrU]
      rw [logsumexp_cast_apply (h := by omega)]
      conv_rhs => rw [logsumexp_cast_apply (h := by omega)]
      simp only [logsumexp_append_apply]
      have hrsubN : n - (u ⊓ n - 1) + (r.val - (n - (u ⊓ n - 1))) = r.val := by omega
      have hrsub : n - U + (r.val - (n - U)) = r.val := by omega
      simp only [hrsubN, hrsub]
      if hc : c.val < r.val then
        simp only [dite_eq_left hc]
      else
        simp only [dite_eq_right hc]
        let qN : Fin (u ⊓ n - 1) := ⟨r.val - (n - (u ⊓ n - 1)), by omega⟩
        let q : Fin U := ⟨r.val - (n - U), by omega⟩
        rw [logsumexp_cast_apply (h := hslice_subN qN)]
        conv_rhs => rw [logsumexp_cast_apply (h := hslice_subOld q)]
        simp only [Function.getSliceFin, GetElem.getElem]
        conv_lhs =>
          rw [hzN]
          rw [index_val]
        conv_rhs =>
          rw [hzH]
          rw [index_val]
        have hidxN :
          (Slice.Add_Mul_DivSub1Sign_2 (l ⊓ n + u ⊓ n - 1) ((l ⊓ n - 1 : ℕ) : ℤ)).toNat = l ⊓ n - 1 := by
          rw [Nat.EqAdd_Mul_DivSub1Sign_2]
          simp
        have hidx :
          (Slice.Add_Mul_DivSub1Sign_2 (L + U + 1) (L : ℤ)).toNat = L := by
          rw [Nat.EqAdd_Mul_DivSub1Sign_2]
          simp
        have hcol : r.val + (l ⊓ n - 1 + (c.val - r.val)) - L = c.val := by omega
        have hcol' : r.val + (L + (c.val - r.val)) - L = c.val := by omega
        have hle : L ≤ r.val + (l ⊓ n - 1 + (c.val - r.val)) := by omega
        have hle' : L ≤ r.val + (L + (c.val - r.val)) := by omega
        have hlt : r.val + (l ⊓ n - 1 + (c.val - r.val)) - L < n := by omega
        have hlt' : r.val + (L + (c.val - r.val)) - L < n := by omega
        simp only [hidxN, hidx, hcol, hcol', hle, hle']
  rw [hHNL, hHNR, hTL, hTR]


-- created on 2022-01-02
-- updated on 2026-12-17
