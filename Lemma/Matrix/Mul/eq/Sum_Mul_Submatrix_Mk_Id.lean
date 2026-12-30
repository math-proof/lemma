import Instance.Coe.Function_Matrix_Fin.Tensor
import Lemma.Matrix.Sum_0.eq.Sum_MulGetS
import Instance.GetElem.FunctionFin.Nat.Type.Fun_Lt
import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Mathlib.Logic.Equiv.Fin.Basic
import Instance.Coe.Tensor.Function_Matrix_Fin
import Def.Matrix.Matrix
import Instance.Analysis.SpecialFunctions.Exponential
import Lean
import Theorem.LinearAlgebra.Matrix.OfFun
import Syntax.Term.Stack
import Def.Matrix.Unexpander
import Syntax.Term.Pow_Prod
import Theorem.Matrix.EqGet.Type
open Matrix
open scoped Matrix


/--
Multi-head attention (MHA) in [Attention Is All You Need](https://arxiv.org/abs/1706.03762), §3.2.2.
X contains n token representations of width d, one per row. These can be input
embeddings with positional information or hidden states from a previous layer.
Each head has its own query, key and value projections. The query projection absorbs
the inverse square root of the key width. Column j selects head j / p and channel j % p.
Multiplying H by the output weights projects each head separately. Summing over
axis zero gives the same result as projecting the concatenated heads.
-/
@[path]
private lemma main
  [ExpField α]
  {n h d r p : ℕ}
-- given
  (X : α ^ (n × d))
  («W^q» «W^k» : α ^ [h × d × r])
  («W^v» : α ^ [h × d × p])
  («W^o» : α ^ [h × p × d]) :
-- imply
  let H : α ^ [h × n × p] := fun i : Fin h => (X * («W^q» : Fin h → α ^ (d × r))[i] * (X * («W^k» : Fin h → α ^ (d × r))[i])ᵀ).softmax * (X * («W^v» : Fin h → α ^ (d × p))[i])
  ([i < n] [j < h * p] ((H : Fin h → α ^ (n × p))[j / p]'(j.divNat.isLt))[i][j % p]'(j.modNat.isLt) : α ^ (n × h * p)) * ([j < h * p] ((«W^o» : Fin h → α ^ (p × d))[j / p]'(j.divNat.isLt))[j % p]'(j.modNat.isLt) : α ^ (h * p × d)) =
    ((H ⬝ «W^o»).sum 0 : α ^ (n × d)) := by
-- proof
  intro H
  rw [Sum_0.eq.Sum_MulGetS]
  generalize (H : Fin h → α ^ (n × p)) = B
  generalize («W^o» : Fin h → α ^ (p × d)) = W
  ext t j
  rw [Matrix.sum_apply, Matrix.mul_apply, ← Equiv.sum_comp (finProdFinEquiv (m := h) (n := p)), Fintype.sum_prod_type]
  have hi (i : Fin h) (k : Fin p) : (finProdFinEquiv (i, k)).divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, k))
  have hk (i : Fin h) (k : Fin p) : (finProdFinEquiv (i, k)).modNat = k :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, k))
  simp only [Fin.divNat, Fin.modNat] at hi hk
  simp only [Matrix.of_apply, GetElem.getElem, hi, hk, Matrix.mul_apply]


-- created on 2026-12-27
-- updated on 2026-12-30
