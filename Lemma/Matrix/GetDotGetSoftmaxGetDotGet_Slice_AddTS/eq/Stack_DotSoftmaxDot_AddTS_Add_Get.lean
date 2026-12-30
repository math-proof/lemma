import Lemma.Matrix.Get_Slice.eq.Fun_OfFun_Get
import Instance.Transpose.Matrix.Matrix
import Notation.Transpose
import Instance.Coe.Int.Nat
import Instance.Coe.FunctionFin_Function.Matrix_Fin
import Lemma.Matrix.Dot.eq.Fun_MulGetS
import Lemma.Matrix.Add.eq.Fun_Add_Get
import Def.Tensor.Tensor
import Instance.Transpose.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.Dot.FunctionFin.Matrix_Fin.FunctionFin
import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
import Def.Matrix.Matrix
import Def.Matrix.Function
import Instance.Analysis.SpecialFunctions.Exponential
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Theorem.Matrix.EqGet.Type
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
open Int Matrix
open scoped Transpose Matrix


/-- With scaling absorbed into `Q`, dot-product attention with clipped relative key and value embeddings
agrees with stacking the attention output of each query. -/
@[path]
private lemma main
  {n d_z k : ℕ}
  {«w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  let K' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n] «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n] «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ (((Kᵀ : Torch.Tensor ℝ [d_z, n]) : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ ^ (n × n)).softmax[:, _] : ℝ ^ (n × 1 × n)) ⬝ (((V : Torch.Tensor ℝ [n, d_z]) : ℝ ^ (n × n × d_z)) + (V' : ℝ ^ (n × n × d_z))) : Fin n → ℝ ^ (1 × d_z))[:, 0] : ℝ ^ (n × d_z)) =
    [i < n] ((Q[i] ⬝ (Kᵀ + K'[i]ᵀ)).softmax ⬝ (V + V'[i])) := by
-- proof
  intro K' V'
  erw [Add.eq.Fun_Add_Get Kᵀ K'ᵀ, Add.eq.Fun_Add_Get V V']
  erw [Get_Slice.eq.Fun_OfFun_Get, Get_Slice.eq.Fun_OfFun_Get]
  simp only [Dot.eq.Fun_MulGetS]
  rfl

/--
Dot-product attention with clipped relative key and value embeddings at integer
positions \(r\). Scaling is omitted. The full attention output equals the stack
of per-query attention outputs. This is the indexed form of the
[Matrix stacking identity](?lemma=Matrix.GetDotGetSoftmaxGetDotGet_Slice_AddTS.eq.Stack_DotSoftmaxDot_AddTS_Add_Get).
-/
@[path]
private lemma indexed
  {n d_z k : ℕ}
  {r : Fin n → ℤ}
  {«w^K» «w^V» : ℝ ^ (2 * k + 1 × d_z)}
-- given
  (Q K V : ℝ ^ (n × d_z)) :
-- imply
  let K' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n] «w^K»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' (i : Fin n) : ℝ ^ (n × d_z) :=
    [j < n] «w^V»[(((k : ℤ) + clip (r[j] - r[i]) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  ((((((Q[:, _] : ℝ ^ (n × 1 × d_z)) ⬝ (((Kᵀ : Torch.Tensor ℝ [d_z, n]) : ℝ ^ (n × d_z × n)) + (K'ᵀ : ℝ ^ (n × d_z × n))) : Fin n → ℝ ^ (1 × n))[:, 0] : ℝ ^ (n × n)).softmax[:, _] : ℝ ^ (n × 1 × n)) ⬝ (((V : Torch.Tensor ℝ [n, d_z]) : ℝ ^ (n × n × d_z)) + (V' : ℝ ^ (n × n × d_z))) : Fin n → ℝ ^ (1 × d_z))[:, 0] : ℝ ^ (n × d_z)) =
    [i < n] ((Q[i] ⬝ (Kᵀ + K'[i]ᵀ)).softmax ⬝ (V + V'[i])) := by
-- proof
  intro K' V'
  erw [Add.eq.Fun_Add_Get Kᵀ K'ᵀ, Add.eq.Fun_Add_Get V V']
  erw [Get_Slice.eq.Fun_OfFun_Get, Get_Slice.eq.Fun_OfFun_Get]
  simp only [Dot.eq.Fun_MulGetS]
  rfl


-- created on 2021-01-03
-- updated on 2026-12-30
