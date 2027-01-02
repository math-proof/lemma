import Lemma.Matrix.Get_Slice.eq.Fun_OfFun_Get
import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
import Instance.Coe.FunctionFin.Tensor
import Lemma.Vector.GetCast.eq.Get.of.Eq
import Lemma.Matrix.XEqSumS_Mul_Get.Injective
import Instance.Coe.FunctionFin.FunctionFin
import Instance.Coe.FunctionFin_Function.Matrix_Fin
import Instance.Coe.Tensor.Function_Matrix_Fin
import Structure.Data.Tensor.Defs
import Instance.Coe.Tensor_PermuteCons_Cons.Tensor_Cons_Cons
import Instance.Coe.Tensor_PermuteCons_Cons_Cons.Tensor_Cons_Cons_Cons
import Lemma.Matrix.Dot.eq.Fun_MulGetS
import Def.Tensor.Nat
import Def.Tensor.FunctionFinHeadD_1Tensor_Tail
import Def.ListNat.ListNat.ListNat
import Def.Data.List.List.Basic
import Lemma.List.ProdSet.eq.MulProd_Mul_Prod.of.GtLength
import Def.Tensor.ListNat
import Def.Data.Vector.Basic.Part2
import Init.Data.List.Nat.Prod
import Def.Tensor.Tensor_EraseIdx.Nat
import Instance.Zero.Tensor
import Instance.One.Tensor
import Instance.NatCast.Tensor
import Instance.NNRatCast.Tensor
import Instance.Add.Tensor
import Instance.HAdd.Tensor.Type.Tensor
import Instance.HAdd.Tensor.Tensor.Tensor
import Instance.HSub.Tensor.Type.Tensor
import Instance.HSub.Tensor.Tensor.Tensor
import Instance.Mul.Tensor
import Instance.HMul.Tensor.Tensor.Tensor
import Instance.HMul.Type.Tensor.Tensor
import Instance.HMul.Tensor.Type.Tensor
import Instance.Div.Tensor
import Instance.HDiv.Tensor.Type.Tensor
import Instance.HDiv.Tensor.Tensor.Tensor
import Instance.Neg.Tensor
import Instance.Inv.Tensor
import Instance.Sub.Tensor
import Instance.SMul.Nat.Tensor
import Instance.SMul.Int.Tensor
import Instance.Pow.Tensor.Nat
import Instance.Pow.Tensor.Int
import Instance.LE.Tensor
import Instance.LT.Tensor
import Def.Tensor_Append.Tensor_Append.Tensor_Append
import Def.ListNat.SimeqSize_FinProd
import Def.Tensor.Tensor.DvdProdS.ListNat
import Def.Data.Tensor.Unsqueeze
import Def.Tensor.Tensor_Set.Nat.FinLength
import Notation.Data.Tensor.Permute
import Def.Tensor.Type
import Def.Tensor_Cons_Cons.Tensor_Cons_ConsAdd.Tensor_Cons_Cons
import Instance.HAppend.FunctionFin.FunctionFin.FunctionFinAdd
import Def.Tensor_Cons.Tensor_ConsAdd.Tensor_Cons
import Def.Slice.FunFinS.Nat
import Lemma.Nat.Le_Sub_1.of.Lt
import Lemma.Nat.LtAddS.is.Lt
import Lemma.Nat.MulMul.eq.Mul_Mul
import Lemma.List.HeadD.eq.Get_0.GtLength_0
import Lemma.List.EqConsGet_0Tail.GtLength_0
import Lemma.Tensor.GtLength_0.of.GtLength_0
import Def.Tensor.Tensor_Drop_Length.In_CartesianProductTake_Length.ListNat
import Def.Tensor.Tensor_AppendMapEnumerate_Fun_LengthIndex_Drop_Length.ListSlice
import Instance.GetElem.Tensor_Cons.Fin.Tensor.Fun_True
import Lemma.Matrix.Add.eq.Fun_Add_Get
import Def.Tensor.Tensor
import Instance.SMul.Function.Matrix
import Instance.Transpose.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.Transpose.Matrix.Matrix
import Notation.Transpose
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.Stack.Unexpander
import Def.Tensor.Unexpander
import Syntax.Data.Tensor.Notation
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Def.FunctionFin_Tensor.Tensor_Cons
open Matrix Hyperreal Vector Int
open scoped Matrix Transpose
set_option maxHeartbeats 999999


private def flatIndex {a b : ℕ} (i : Fin a) (j : Fin b) : Fin (a * b) :=
  have h : i.val * b + j.val < a * b := by
    have := Nat.mul_le_mul i.isLt (Nat.le_refl b)
    rw [Nat.succ_mul] at this
    omega
  ⟨i.val * b + j.val, h⟩


/-- Indexing a stack along its first axis recovers the corresponding array. -/
@[path]
private lemma get_stack {a : ℕ} {s : List ℕ}
-- given
  (f : Fin a → NDArray ℝ s) (i : Fin a) :
-- imply
  (NDArray.Stack a f)[i] = f[i] :=
-- proof
  Tensor.EqGetStack.ndarray f i

/--
Gathering columns and permuting the axes gives the same entries in both layouts.
The key layout places the gathered index last, and the value layout places it second.
-/
@[path]
private lemma gather_entries {m n r : ℕ}
-- given
  (X : ℝ ^ (n × n × r)) (d : Fin m → Fin n)
  (i : Fin n) (j : Fin m) (k : Fin r) :
-- imply
  let Y := [j : m] X.toNDArray[:, d[j]]
  (Y.permute 0 2 : Fin n → ℝ ^ (r × m)) i k j = (X : Fin n → ℝ ^ (n × r)) i d[j] k ∧
    (Y.permute 0 1 : Fin n → ℝ ^ (m × r)) i j k = (X : Fin n → ℝ ^ (n × r)) i d[j] k := by
-- proof
  intro Y
  have hy : Y[j][i][k].item = (X : Fin n → ℝ ^ (n × r)) i d[j] k := by
    unfold Y
    erw [get_stack, get_stack]
    change X.data ((List.equivFin [n, n, r]).symm _) = X.data (i, d[j], k, PUnit.unit)
    apply congrArg X.data
    apply (List.equivFin [n, n, r]).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    change i.val * (n * (r * 1)) + (d[j].val * (r * 1) + (k.val * 1 + 0)) =
      0 + 1 * k.val + r * 1 * d[j].val + n * (r * 1) * i.val
    ring
  constructor
  all_goals
    first
    | change (Y.permuteHead 3).data (flatIndex i (flatIndex k (flatIndex j (0 : Fin 1)))) = _
    | change (Y.permuteHead 2).data (flatIndex i (flatIndex j (flatIndex k (0 : Fin 1)))) = _
    simp [NDArray.permuteHead, NDArray.rotate, flatIndex]
    erw [GetCast.eq.Get.of.Eq.fun]
    simp only [Function.flatten]
    erw [GetCast.eq.Get.of.Eq.fun, GetCast.eq.Get.of.Eq.fun]
    simp [Function.flatten, Function.transpose, Function.splitAt, List.drop]
    refine Eq.trans ?_ hy
    apply congrArg Y.data
    apply Fin.ext
    first
    | change (i.val * (r * m) + (k.val * m + j.val)) / 1 / (m * 1) + n * r * ((i.val * (r * m) + (k.val * m + j.val)) / 1 % (m * 1)) = j.val * (n * (r * 1)) + (i.val * (r * 1) + (k.val * 1 + 0))
    | change (i.val * (m * r) + (j.val * r + k.val)) % (r * 1) + r * ((i.val * (m * r) + (j.val * r + k.val)) / (r * 1) / (m * 1) + n * ((i.val * (m * r) + (j.val * r + k.val)) / (r * 1) % (m * 1))) = j.val * (n * (r * 1)) + (i.val * (r * 1) + (k.val * 1 + 0))
  all_goals try solve | simp [List.drop, Nat.mul_comm, Nat.mul_left_comm]
  ·
    simp only [Nat.div_one, Nat.mul_one]
    rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ m, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.mul_add_mod, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
    ring
  ·
    simp only [Nat.mul_one]
    rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ r, Nat.mul_add_div (Nat.zero_lt_of_lt k.isLt), Nat.mul_add_mod, Nat.div_eq_of_lt k.isLt, Nat.mod_eq_of_lt k.isLt, Nat.add_zero, Nat.mul_comm _ m, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.mul_add_mod, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt]
    ring

-- Keep ∞ scalar in the mask instead of broadcasting it to a square matrix.
attribute [-instance] instCoeNDArrayMatrix instCoeTorchTensorMatrix instCoeTensorMatrix in
/--
Gathering distinct positions preserves masked relative attention up to infinitesimals.
The clipped offsets use the original positions `d[j]` for both keys and values.
Scaling is absorbed into `Q`.
-/
@[path]
private lemma main
  [NeZero (m : ℕ)]
  {n d_z k : ℕ}
  {d : Fin m → Fin n}
  {«w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (h : d.Injective)
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  let K' : ℝ ^ (n × n × d_z) := ([i : n] [j : n] «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)).toTorch
  let V' : ℝ ^ (n × n × d_z) := ([i : n] [j : n] «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)).toTorch
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ (((Kᵀ : Torch.Tensor ℝ [d_z, n]) : ℝ ^ (n × d_z × n)) + ((K' : Fin n → ℝ ^ (n × d_z))ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) - (((𝟙[n, n] : ℝ* ^ (n × n)) - ([j < n] (j ∈ Finset.univ.image d : Bool).toNat : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ (n × n)))) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ ((((V : ℝ* ^ (n × d_z)) : Torch.Tensor ℝ* [n, d_z]) : ℝ* ^ (n × n × d_z)) + (((V' : Fin n → ℝ ^ (n × d_z)) : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ (((([j < m] K[d[j]] : ℝ ^ (m × d_z))ᵀ : Torch.Tensor ℝ [d_z, m]) : ℝ ^ (n × d_z × m)) + ((([j : m] K'.toNDArray[:, d[j]]).permute 0 2 : Fin n → ℝ ^ (d_z × m)) : ℝ ^ (n × d_z × m))) : Fin n → ℝ ^ (1 × m))[:, 0] : ℝ ^ (n × m)).softmax[:, _] : ℝ ^ (n × 1 × m)) ⬝ (((([j < m] V[d[j]] : ℝ ^ (m × d_z)) : Torch.Tensor ℝ [m, d_z]) : ℝ ^ (n × m × d_z)) + ((([j : m] V'.toNDArray[:, d[j]]).permute 0 1 : Fin n → ℝ ^ (m × d_z)) : ℝ ^ (n × m × d_z))) : Fin n → ℝ ^ (1 × d_z))[:, 0] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z)) := by
-- proof
  intro K' V'
  have hΞ : ([j < n] (j ∈ Finset.univ.image d : Bool).toNat : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ (n × n)) =
      ([_ < n] [j < n] (j ∈ Finset.univ.image d : Bool).toNat : ℝ* ^ (n × n)) := by
    ext i j
    simp [Matrix.of_apply]
    exact mul_one _
  have hK : (([j : m] K'.toNDArray[:, d[j]]).permute 0 2 : Fin n → ℝ ^ (d_z × m)) =
    fun i => (Matrix.of fun k j => (K' : Fin n → ℝ ^ (n × d_z)) i d[j] k : ℝ ^ (d_z × m)) := by
    funext i
    ext k j
    exact (gather_entries K' d i j k).1
  have hV : (([j : m] V'.toNDArray[:, d[j]]).permute 0 1 : Fin n → ℝ ^ (m × d_z)) =
    fun i => (Matrix.of fun j k => (V' : Fin n → ℝ ^ (n × d_z)) i d[j] k : ℝ ^ (m × d_z)) := by
    funext i
    ext j k
    exact (gather_entries V' d i j k).2
  rw [hΞ, hK, hV]
  erw [Add.eq.Fun_Add_Get, Add.eq.Fun_Add_Get, Add.eq.Fun_Add_Get, Add.eq.Fun_Add_Get]
  erw [Get_Slice.eq.Fun_OfFun_Get, Get_Slice.eq.Fun_OfFun_Get, Get_Slice.eq.Fun_OfFun_Get]
  simp only [Dot.eq.Fun_MulGetS]
  let A : ℝ ^ (n × n) := [i < n] [j < n] ∑ k : Fin d_z, Q[i][k] * (K[j][k] + (K' : Fin n → ℝ ^ (n × d_z))[i][j][k])
  intro i a
  exact XEqSumS_Mul_Get.Injective h A i (fun j => (V + (V' : Fin n → ℝ ^ (n × d_z))[i])[j][a])



attribute [-instance] instCoeNDArrayMatrix instCoeTorchTensorMatrix instCoeTensorMatrix in
/--
Gathering distinct indices preserves masked attention with integer position labels.
Keys and values use the original labels at the selected indices before clipping.
The labels may repeat. Scaling is absorbed into `Q`.
-/
@[path]
private lemma indexed
  [NeZero (m : ℕ)]
  {n d_z k : ℕ}
  {d : Fin m → Fin n}
  {r : Fin n → ℤ}
  {«w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (h : d.Injective)
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  let K' : ℝ ^ (n × n × d_z) := ([i : n] [j : n] «w^K»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)).toTorch
  let V' : ℝ ^ (n × n × d_z) := ([i : n] [j : n] «w^V»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)).toTorch
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ (((Kᵀ : Torch.Tensor ℝ [d_z, n]) : ℝ ^ (n × d_z × n)) + ((K' : Fin n → ℝ ^ (n × d_z))ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ* ^ (n × n)) - (((𝟙[n, n] : ℝ* ^ (n × n)) - ([j < n] (j ∈ Finset.univ.image d : Bool).toNat : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ (n × n)))) * ∞).softmax[:, _] : ℝ* ^ (n × 1 × n)) ⬝ ((((V : ℝ* ^ (n × d_z)) : Torch.Tensor ℝ* [n, d_z]) : ℝ* ^ (n × n × d_z)) + (((V' : Fin n → ℝ ^ (n × d_z)) : Fin n → ℝ* ^ (n × d_z)) : ℝ* ^ (n × n × d_z))) : Fin n → ℝ* ^ (1 × d_z))[:, 0] ≈
    (↑((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ (((([j < m] K[d[j]] : ℝ ^ (m × d_z))ᵀ : Torch.Tensor ℝ [d_z, m]) : ℝ ^ (n × d_z × m)) + ((([j : m] K'.toNDArray[:, d[j]]).permute 0 2 : Fin n → ℝ ^ (d_z × m)) : ℝ ^ (n × d_z × m))) : Fin n → ℝ ^ (1 × m))[:, 0] : ℝ ^ (n × m)).softmax[:, _] : ℝ ^ (n × 1 × m)) ⬝ (((([j < m] V[d[j]] : ℝ ^ (m × d_z)) : Torch.Tensor ℝ [m, d_z]) : ℝ ^ (n × m × d_z)) + ((([j : m] V'.toNDArray[:, d[j]]).permute 0 1 : Fin n → ℝ ^ (m × d_z)) : ℝ ^ (n × m × d_z))) : Fin n → ℝ ^ (1 × d_z))[:, 0] : ℝ ^ (n × d_z)) : ℝ* ^ (n × d_z)) := by
-- proof
  intro K' V'
  have hΞ : ([j < n] (j ∈ Finset.univ.image d : Bool).toNat : Fin n → ℝ*) • (𝟙[n, n] : ℝ* ^ (n × n)) =
      ([_ < n] [j < n] (j ∈ Finset.univ.image d : Bool).toNat : ℝ* ^ (n × n)) := by
    ext i j
    simp [Matrix.of_apply]
    exact mul_one _
  have hK : (([j : m] K'.toNDArray[:, d[j]]).permute 0 2 : Fin n → ℝ ^ (d_z × m)) =
    fun i => (Matrix.of fun k j => (K' : Fin n → ℝ ^ (n × d_z)) i d[j] k : ℝ ^ (d_z × m)) := by
    funext i
    ext k j
    exact (gather_entries K' d i j k).1
  have hV : (([j : m] V'.toNDArray[:, d[j]]).permute 0 1 : Fin n → ℝ ^ (m × d_z)) =
    fun i => (Matrix.of fun j k => (V' : Fin n → ℝ ^ (n × d_z)) i d[j] k : ℝ ^ (m × d_z)) := by
    funext i
    ext j k
    exact (gather_entries V' d i j k).2
  rw [hΞ, hK, hV]
  erw [Add.eq.Fun_Add_Get, Add.eq.Fun_Add_Get, Add.eq.Fun_Add_Get, Add.eq.Fun_Add_Get]
  erw [Get_Slice.eq.Fun_OfFun_Get, Get_Slice.eq.Fun_OfFun_Get, Get_Slice.eq.Fun_OfFun_Get]
  simp only [Dot.eq.Fun_MulGetS]
  let A : ℝ ^ (n × n) := [i < n] [j < n] ∑ k : Fin d_z, Q[i][k] * (K[j][k] + (K' : Fin n → ℝ ^ (n × d_z))[i][j][k])
  intro i a
  exact XEqSumS_Mul_Get.Injective h A i (fun j => (V + (V' : Fin n → ℝ ^ (n × d_z))[i])[j][a])


-- created on 2022-01-11
-- updated on 2027-01-01
