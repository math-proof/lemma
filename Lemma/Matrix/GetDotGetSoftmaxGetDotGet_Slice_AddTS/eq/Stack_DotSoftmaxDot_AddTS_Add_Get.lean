import Instance.Transpose.Matrix.Matrix
import Notation.Transpose
import Instance.Coe.Int.Nat
import Instance.Coe.FunctionFin_Function.Matrix_Fin
import Instance.Dot.Function_Matrix_Fin.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.HAdd.Matrix_Fin.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.Transpose.Function_Matrix_Fin.Function_Matrix_Fin
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Instance.Dot.FunctionFin.Matrix_Fin.FunctionFin
import Lemma.Int.Add_Clip_Neg.lt.AddMul2_1
import Def.Matrix.Matrix
import Def.Matrix.Function
import Instance.Analysis.SpecialFunctions.Exponential
import Syntax.LinearAlgebra.Matrix.Notation
import Syntax.LinearAlgebra.Matrix.Pow
import Theorem.Matrix.EqGet.Type
open Int Matrix
open scoped Transpose Matrix


/-- With scaling absorbed into `Q`, dot-product attention with clipped relative key and value embeddings
agrees with stacking the attention output of each query. -/
@[path]
private lemma main
  {n d_z k : ℕ}
  {«w^K» «w^V» : ℝ ^ [2 * k + 1, d_z]}
-- given
  (Q K V : ℝ ^ [n, d_z]) :
-- imply
  let K' (i : Fin n) : ℝ ^ [n, d_z] :=
    [j < n] «w^K»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  let V' (i : Fin n) : ℝ ^ [n, d_z] :=
    [j < n] «w^V»[(((k : ℤ) + clip ((j : ℤ) - i) (-k) k : ℤ) : ℕ)]'(Add_Clip_Neg.lt.AddMul2_1 k _)
  (((Matrix.softmax ((Q[:, _] ⬝ (Kᵀ + K'ᵀ))[:, 0] : ℝ ^ [n, n]))[:, _] ⬝ (V + V'))[:, 0] : ℝ ^ [n, d_z]) =
    [i < n] ((Q[i] ⬝ (Kᵀ + K'[i]ᵀ)).softmax ⬝ (V + V'[i])) :=
-- proof
  rfl


-- created on 2021-01-03
-- updated on 2026-12-22
