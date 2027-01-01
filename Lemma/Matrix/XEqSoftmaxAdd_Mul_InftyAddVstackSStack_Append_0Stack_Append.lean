import Instance.Coe.FunctionFin.FunctionFin
import Lemma.Vector.GetAppend.eq.Ite_Get
import Lemma.Vector.GetGet_Slice.eq.Get_Add
import Lemma.Matrix.Lt0SumExpGet
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Def.ListNat.ListNat.ListNat
import Def.Tensor.Tensor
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
import Lemma.Matrix.XEqSoftmaxAdd_Mul_InftyDivBandPartExp
import Lemma.Matrix.BandPart_Sub_1.eq.AddVstackSStack_Append_0Stack_Append
import Lemma.Set.In_Ioo.is.Lt.Lt
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Vector.GetGetSlice.eq.Get_Add.of.GtSubMin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Lattice
import Notation.Transpose
import Mathlib.Tactic.Linarith
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Mathlib.Order.Interval.Set.Defs
import Instance.HSub.MatrixFin.FunctionFin_FunctionFin1.MatrixFin
import Instance.Transpose.Matrix.Matrix
import Lemma.Nat.EqAdd_Mul_DivSub1Sign_2
import Lemma.Vector.GetIndices.eq.AddToNatAdd_Mul_DivSub1Sign_2.of.Gt_0
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open Matrix Hyperreal List Vector Fin Set Nat Stack_IteIn_Ioo_Add.eq.AddVstackSStack_Append_0Stack_Append
open scoped Matrix Transpose
set_option maxHeartbeats 800000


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
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n].exp : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n].exp : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ (n × u ⊓ n)) :
      ℝ ^ (n × l ⊓ n + u ⊓ n - 1)) / (([i < n] A[i, (i + 1 - l : ℕ): n ⊓ (i + u)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    ↑((Matrix.vstack
          ([i < l ⊓ n]
            (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
          ([i < n - l ⊓ n]
            ((0 : Fin (i + 1) → ℝ) ++ ((z[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
          ℝ ^ (n × n)) + (Matrix.vstack
            ([i < n - u ⊓ n]
              ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
            ([i < u ⊓ n]
              ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((z[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ) : Fin n → ℝ)) :
            ℝ ^ (n × n))) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z i j
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  have hD (r : Fin n) :
    Function.sum (Function.exp (Function.getSliceFin A[r]
          ⟨((r : ℕ) - (l - 1) : ℕ), (n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ), 1⟩)) =
        Function.sum (Function.exp (Function.getSliceFin A[r]
          ⟨(r + 1 - l : ℕ), ((n : ℤ) ⊓ ((r : ℤ) + u)), 1⟩)) := by
    have hstart : (r : ℕ) - (l - 1) = r.val + 1 - l := by omega
    have hstop : ((n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ) : ℤ) = (n : ℤ) ⊓ ((r : ℤ) + u) := by
      have hnat : (r : ℕ) + (u - 1) + 1 = (r : ℕ) + u := by omega
      rw [hnat, Nat.cast_min, Nat.cast_add]
    have hs : (⟨((r : ℕ) - (l - 1) : ℕ), (n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ), 1⟩ : Slice) =
        ⟨(r + 1 - l : ℕ), ((n : ℤ) ⊓ ((r : ℤ) + u)), 1⟩ := by
      rw [hstart, hstop]
    rw [hs]
  have hnew := XEqSoftmaxAdd_Mul_InftyDivBandPartExp (n := n) (l := l - 1) (u := u - 1) A
  have hbr :
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) =
      ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1)) * ∞) := by
    ext i j
    change (A : ℝ* ^ (n × n)) i j + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞ =
      (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1)) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  rw [hbr]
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
  obtain hb | hb := em ((j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)))
  ·
    simp only [hb, dite_true]
    rfl
  ·
    simp only [hb, dite_false]
    exact zero_div _

/--
The compact band has \(L\) slots before the diagonal and \(U\) after it.
Including the diagonal gives \(L+U+1\) columns. Pad missing columns with zero,
normalize each row, then add the strictly lower and upper blocks.

This is the TensorFlow-safe formulation of the band-masked softmax window: it
has the same window entries and row sums as the
[torch counterpart](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append), and differs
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
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n].exp : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n].exp : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ (n × u ⊓ n)) :
      ℝ ^ (n × l ⊓ n + u ⊓ n - 1)) / (([i < n] A[i, (i + 1 - l : ℕ): n ⊓ (i + u)].exp.sum : Fin n → ℝ) :
        Fin 1 → Fin n → ℝ)ᵀ
  ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    ↑((Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ) ++ ((z[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ) : Fin n → ℝ)) :
      ℝ ^ (n × n)) + (Matrix.vstack
        ([i < n - (u ⊓ n - 1)]
          ((0 : Fin i → ℝ) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
        ([i < u ⊓ n - 1]
          ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ) ++ ((z[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ) : Fin n → ℝ)) :
        ℝ ^ (n × n))) := by
-- proof
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ z i j
  have hl : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
  have hu : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (NeZero.ne u)
  have hD (r : Fin n) :
    Function.sum (Function.exp (Function.getSliceFin A[r]
          ⟨((r : ℕ) - (l - 1) : ℕ), (n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ), 1⟩)) =
        Function.sum (Function.exp (Function.getSliceFin A[r]
          ⟨(r + 1 - l : ℕ), ((n : ℤ) ⊓ ((r : ℤ) + u)), 1⟩)) := by
    have hstart : (r : ℕ) - (l - 1) = r.val + 1 - l := by omega
    have hstop : ((n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ) : ℤ) = (n : ℤ) ⊓ ((r : ℤ) + u) := by
      have hnat : (r : ℕ) + (u - 1) + 1 = (r : ℕ) + u := by omega
      rw [hnat, Nat.cast_min, Nat.cast_add]
    have hs : (⟨((r : ℕ) - (l - 1) : ℕ), (n ⊓ ((r : ℕ) + (u - 1) + 1) : ℕ), 1⟩ : Slice) =
        ⟨(r + 1 - l : ℕ), ((n : ℤ) ⊓ ((r : ℤ) + u)), 1⟩ := by
      rw [hstart, hstop]
    rw [hs]
  have hnew := XEqSoftmaxAdd_Mul_InftyDivBandPartExp (n := n) (l := l - 1) (u := u - 1) A
  have hbr :
    ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞) =
      ((A : ℝ* ^ (n × n)) - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1)) * ∞) := by
    ext i j
    change (A : ℝ* ^ (n × n)) i j + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) i j * ∞ =
      (A : ℝ* ^ (n × n)) i j - ((𝟙[n, n] : ℝ* ^ (n × n)) - (𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1)) i j * ∞
    simp only [Matrix.sub_apply, Matrix.of_apply, Nat.cast_one]
    ring
  rw [hbr]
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
  obtain hb | hb := em ((j : ℤ) ∈ Set.Ioo ((i : ℤ) - (l : ℤ)) ((i : ℤ) + (u : ℤ)))
  ·
    simp only [hb, dite_true]
    rfl
  ·
    simp only [hb, dite_false]
    exact zero_div _

private lemma score_slice {n : ℕ} {a b : ℤ}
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

/-- Log-sum-exp form of the PyTorch block softmax.

Negative infinity pads the compact scores before row normalization. Reassembly exponentiates only valid slices and fills the remaining positions with zeros, yielding the [division form](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append). -/

@[path]
private lemma logsumexp
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[i, :i] : Fin i → ℝ) : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) : Fin (l ⊓ n - 1) → ℝ*)))
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
        ℝ* ^ (n × u ⊓ n)) :
      ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) - (([i < n]
        (A[i, (i + 1 - l : ℕ): n ⊓ (i + u)].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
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
  intro _ _ fa fb fc fd _ _ _ _ _ ha _ hb hc hd _ z i j
  have hl := NeZero.pos l
  have hu := NeZero.pos u
  have hn := Fin.pos i
  let B : ℝ ^ (n × l ⊓ n + u ⊓ n - 1) :=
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
  let zB : ℝ ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] ((0 : Fin (l ⊓ n - 1 - i) → ℝ) ++ (A[i, :i].exp : Fin i → ℝ) : Fin (l ⊓ n - 1) → ℝ))
        ([i < n - l ⊓ n] (A[i + l ⊓ n, i + 1:i + l ⊓ n].exp : Fin (l ⊓ n - 1) → ℝ)))
      (Matrix.vstack
        ([i < n - u ⊓ n] (A[i, i:i + u ⊓ n].exp : Fin (u ⊓ n) → ℝ))
        ([i < u ⊓ n] ((A[i + n - u ⊓ n, i + n - u ⊓ n:n].exp : Fin (u ⊓ n - i) → ℝ) ++ (0 : Fin i → ℝ) : Fin (u ⊓ n) → ℝ)) :
        ℝ ^ (n × u ⊓ n)) :
      ℝ ^ (n × l ⊓ n + u ⊓ n - 1))
  let R : ℝ ^ (n × l ⊓ n + u ⊓ n - 1) :=
    zB / (([i < n] A[i, (i + 1 - l : ℕ): n ⊓ (i + u)].exp.sum : Fin n → ℝ) : Fin 1 → Fin n → ℝ)ᵀ
  let P : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[i, :i] : Fin i → ℝ) : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) : Fin (l ⊓ n - 1) → ℝ*)))
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
        ℝ* ^ (n × u ⊓ n)) :
      ℝ* ^ (n × l ⊓ n + u ⊓ n - 1))
  have exp_cast {p q : ℕ} (h : p = q) (x : Fin p → ℝ) (j : Fin q) :
    cast (congrArg (fun m => Fin m → ℝ) h) x.exp j =
      Real.exp (cast (congrArg (fun m => Fin m → ℝ) h) x j) := by
    subst q
    rfl
  have hp (i : Fin n) (k : Fin (l ⊓ n + u ⊓ n - 1))
    (h1 : l ⊓ n - 1 ≤ i.val + k.val) (h2 : i.val + k.val < n + (l ⊓ n - 1)) :
    P i k = ↑(B i k) ∧ zB i k = Real.exp (B i k) := by
    have hi := i.isLt
    simp only [P, B, zB, hcast (p := l ⊓ n - 1 + u ⊓ n) (q := l ⊓ n + u ⊓ n - 1),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le (show l ⊓ n ≤ n from inf_le_right)),
      CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel (show u ⊓ n ≤ n from inf_le_right)),
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.hstack, Matrix.vstack, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply]
    split_ifs <;> try omega
    all_goals try exact ⟨rfl, rfl⟩
    all_goals
      simp (disch := first | omega | simp only [LengthSlice.eq.SubMin]; omega)
        [-Int.natCast_add, GetCast.eq.Get.of.Eq.fun, GetAppend.eq.Ite_Get.fun, GetElem.getElem]
    all_goals (try split_ifs) <;> try omega
    · exact ⟨rfl, exp_cast (ha ⟨i, by omega⟩).out _ _⟩
    · exact exp_cast (hb ⟨i.val - l ⊓ n, by omega⟩).out _ _
    · exact exp_cast (hc ⟨i, by omega⟩).out _ _
    · exact ⟨rfl, exp_cast (hd ⟨i.val - (n - u ⊓ n), by omega⟩).out _ _⟩
  have hz (r : Fin n) (k : Fin (l ⊓ n + u ⊓ n - 1))
    (h1 : l ⊓ n - 1 ≤ r.val + k.val) (h2 : r.val + k.val < n + (l ⊓ n - 1)) :
    Exp.exp (z r k) = ↑(R r k) := by
    let c := A[r, (r + 1 - l : ℕ): n ⊓ (r + u)].exp.sum
    have hc : 0 < c := A.Lt0SumExpGet (l := l) (u := u) r
    change Hyperreal.exp (P r k - ↑(Real.log c)) = ↑(zB r k / c)
    obtain ⟨hP, hB⟩ := hp r k h1 h2
    rw [hP, hB, ← Hyperreal.coe_sub]
    change Hyperreal.ofReal (Real.exp (B r k - Real.log c)) = _
    rw [Real.exp_sub, Real.exp_log hc]
  refine (main (l := l) (u := u) A i j).trans (Hyperreal.XEq.of.Eq ?_)
  change ((↑((Matrix.vstack
          ([i < l ⊓ n]
            (((R[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[l ⊓ n - 1 - i: l ⊓ n - 1] : Fin i → ℝ) ++ (0 : Fin (n - i) → ℝ) : Fin n → ℝ))
          ([i < n - l ⊓ n]
            ((0 : Fin (i + 1) → ℝ) ++ ((R[i + l ⊓ n]'(by omega))[0: l ⊓ n - 1] : Fin (l ⊓ n - 1) → ℝ) ++ (0 : Fin (n - i - l ⊓ n) → ℝ) : Fin n → ℝ)) :
          ℝ ^ (n × n)) + (Matrix.vstack
            ([i < n - u ⊓ n]
              ((0 : Fin i → ℝ) ++ ((R[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1] : Fin (u ⊓ n) → ℝ) ++ (0 : Fin (n - i - u ⊓ n) → ℝ) : Fin n → ℝ))
            ([i < u ⊓ n]
              ((0 : Fin (i + n - u ⊓ n) → ℝ) ++ ((R[i + n - u ⊓ n]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[l ⊓ n - 1: l ⊓ n + u ⊓ n - 1 - i] : Fin (u ⊓ n - i) → ℝ) : Fin n → ℝ)) :
            ℝ ^ (n × n))) : ℝ* ^ (n × n)) i j) = _
  simp only [CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.add_sub_of_le (show l ⊓ n ≤ n from inf_le_right)),
    CastCongrArgFun_Pow.eq.ReindexFinCongr_ReflFin.Eq (Nat.sub_add_cancel (show u ⊓ n ≤ n from inf_le_right)),
    Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast, Equiv.refl_symm, Equiv.refl_apply, Matrix.vstack, Matrix.of_apply, GetElem.getElem, Hyperreal.coe_add]
  have hexp (r : Fin n) {a b : ℤ} (k : Fin (Slice.length ⟨a, b, 1⟩ (l ⊓ n + u ⊓ n - 1)))
    (ha : a ≥ 0) (hb : b ≥ 0)
    (h1 : l ⊓ n - 1 ≤ r.val + (a.toNat + k.val))
    (h2 : r.val + (a.toNat + k.val) < n + (l ⊓ n - 1)) :
    Hyperreal.ofReal ((R r).getSliceFin ⟨a, b, 1⟩ k) =
      Exp.exp ((z r).getSliceFin ⟨a, b, 1⟩ k) := by
    rw [score_slice _ _ ha hb, score_slice _ _ ha hb, hz _ _ h1 h2]
  apply congrArg₂ (· + ·)
  all_goals split_ifs
  all_goals erw [GetCast.eq.Get.of.Eq.fun, GetCast.eq.Get.of.Eq.fun]
  all_goals try omega
  all_goals simp only [GetAppend.eq.Ite_Get.fun, Fin.val_cast]
  all_goals split_ifs <;> try simp only [Pi.zero_apply, Hyperreal.coe_zero]
  all_goals try rfl
  all_goals simp only [Function.exp]
  ·
    have h := (fa ⟨i.val, by omega⟩).out
    erw [GetCast.eq.Get.of.Eq.fun (h := h), GetCast.eq.Get.of.Eq.fun (h := h)]
    apply hexp <;> (try simp only [Fin.val_cast]) <;> omega
  ·
    have h := fb.out
    erw [GetCast.eq.Get.of.Eq.fun (h := h), GetCast.eq.Get.of.Eq.fun (h := h)]
    apply hexp <;> (try simp only [Fin.val_cast]) <;> omega
  ·
    have h := fc.out
    erw [GetCast.eq.Get.of.Eq.fun (h := h), GetCast.eq.Get.of.Eq.fun (h := h)]
    apply hexp <;> (try simp only [Fin.val_cast]) <;> omega
  ·
    have h := (fd ⟨i.val - (n - u ⊓ n), by omega⟩).out
    erw [GetCast.eq.Get.of.Eq.fun (h := h), GetCast.eq.Get.of.Eq.fun (h := h)]
    apply hexp <;> (try simp only [Fin.val_cast]) <;> omega

/-- Log-sum-exp form of the TensorFlow block softmax.

The row partition matches the [TensorFlow counterpart](?lemma=Matrix.XEqSoftmaxAdd_Mul_InftyAddVstackSStack_Append_0Stack_Append.tf): the boundary rows sit in the lower blocks, and exp is applied to each scattered finite slice. -/

@[path]
private lemma logsumexp_tf
  [NeZero (l : ℕ)]
  [NeZero (u : ℕ)]
  {n : ℕ}
-- given
  (A : ℝ ^ (n × n)) :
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
  let z : ℝ* ^ (n × l ⊓ n + u ⊓ n - 1) :=
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[i, :i] : Fin i → ℝ) : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) : Fin (l ⊓ n - 1) → ℝ*)))
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
        ℝ* ^ (n × u ⊓ n)) :
      ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) - (([i < n]
        (A[i, (i + 1 - l : ℕ): n ⊓ (i + u)].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ
  ((A : ℝ* ^ (n × n)) + ((𝟙[n, n] : ℝ* ^ (n × n)).band_part (l - 1) (u - 1) - (𝟙[n, n] : ℝ* ^ (n × n))) * ∞).softmax ≈
    ((Matrix.vstack
      ([i < l ⊓ n - 1]
        (((z[i]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[(l ⊓ n - 1 - i : ℕ): (l ⊓ n - 1 : ℕ)] : Fin i → ℝ*).exp ++ (0 : Fin (n - i) → ℝ*) : Fin n → ℝ*))
      ([i < n - (l ⊓ n - 1)]
        ((0 : Fin i → ℝ*) ++ ((z[i + (l ⊓ n - 1)]'(by have := i.isLt; have := inf_le_right (a := l) (b := n); omega))[0: (l ⊓ n - 1 : ℕ)] : Fin (l ⊓ n - 1) → ℝ*).exp ++ (0 : Fin (n - i - (l ⊓ n - 1)) → ℝ*) : Fin n → ℝ*)) :
      ℝ* ^ (n × n)) + (Matrix.vstack
        ([i < n - (u ⊓ n - 1)]
          ((0 : Fin i → ℝ*) ++ ((z[i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 : ℕ)] : Fin (u ⊓ n) → ℝ*).exp ++ (0 : Fin (n - i - u ⊓ n) → ℝ*) : Fin n → ℝ*))
        ([i < u ⊓ n - 1]
          ((0 : Fin (n - (u ⊓ n - 1) + i) → ℝ*) ++ ((z[n - (u ⊓ n - 1) + i]'(by have := i.isLt; have := inf_le_right (a := u) (b := n); omega))[(l ⊓ n - 1 : ℕ): (l ⊓ n + u ⊓ n - 1 - (i + 1) : ℕ)] : Fin (u ⊓ n - 1 - i) → ℝ*).exp : Fin n → ℝ*)) :
        ℝ* ^ (n × n))) := by
-- proof
  iterate 19 intro
  intro z i j
  have hl := NeZero.pos l
  have hu := NeZero.pos u
  have hn := Fin.pos i
  have len {a b : ℤ} {m : ℕ} (ha : a ≥ 0) (hb : b ≥ 0) :
    Slice.length ⟨a, b, 1⟩ m = b.toNat ⊓ m - a.toNat := by
    lift a to ℕ using ha
    lift b to ℕ using hb
    simpa using LengthSlice.eq.SubMin b m a
  refine (logsumexp (l := l) (u := u) A i j).trans (Hyperreal.XEq.of.Eq ?_)
  have hz : z =
    (Matrix.hstack (m := n) (n := l ⊓ n - 1)
      (Matrix.vstack
        ([i < l ⊓ n] (-∞ * (1 : Fin (l ⊓ n - 1 - i) → ℝ*) ++ ((A[i, :i] : Fin i → ℝ) : Fin i → ℝ*) : Fin (l ⊓ n - 1) → ℝ*))
        ([i < n - l ⊓ n] ((A[i + l ⊓ n, i + 1:i + l ⊓ n] : Fin (l ⊓ n - 1) → ℝ) : Fin (l ⊓ n - 1) → ℝ*)))
      (Matrix.vstack
        ([i < n - u ⊓ n] ((A[i, i:i + u ⊓ n] : Fin (u ⊓ n) → ℝ) : Fin (u ⊓ n) → ℝ*))
        ([i < u ⊓ n] (((A[i + n - u ⊓ n, i + n - u ⊓ n:n] : Fin (u ⊓ n - i) → ℝ) : Fin (u ⊓ n - i) → ℝ*) ++ -∞ * (1 : Fin i → ℝ*) : Fin (u ⊓ n) → ℝ*)) :
        ℝ* ^ (n × u ⊓ n)) :
      ℝ* ^ (n × l ⊓ n + u ⊓ n - 1)) - (([i < n]
        (A[i, (i + 1 - l : ℕ): n ⊓ (i + u)].exp.sum.log : ℝ*) : Fin n → ℝ*) : Fin 1 → Fin n → ℝ*)ᵀ := rfl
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
    rw [score_slice _ _ (by omega) (by omega), score_slice _ _ (by omega) (by omega)]
    apply congrArg Hyperreal.exp
    congr 1 <;> apply Fin.ext <;> simp only [Fin.val_cast] <;> omega


-- created on 2022-01-02
-- updated on 2027-01-01
