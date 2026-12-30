import Instance.GetElem.MatrixFin.Nat.Function.Fun_Lt
import Theorem.Matrix.EqGet.Type
import Lemma.Matrix.Dot.eq.Fun_MulGetS
import Def.Tensor.Tensor
import Instance.Coe.Tensor.Tensor
import Syntax.Term.Get_Slice
open Matrix


/-- Inserting a singleton axis makes each row a one-row matrix in the batch. -/
@[path]
private lemma main {n m : ℕ}
-- given
  (Q : α ^ (n × m)) :
-- imply
  (Q[:, _] : α ^ (n × 1 × m)) =
    ((fun i : Fin n => Matrix.of fun _ : Fin 1 => Q[i]) : α ^ (n × 1 × m)) := by
-- proof
  apply congrArg Torch.Tensor.mk
  funext ⟨i, j, k, u⟩
  let t := finProdFinEquiv (k, (List.equivFin []) u)
  let s := finProdFinEquiv (j, t)
  let x := finProdFinEquiv (i, s)
  change Q (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm (finProdFinEquiv.symm (finProdFinEquiv.symm x).2).2).1 = Q i k
  simp only [x, s, t, Equiv.symm_apply_apply]


-- created on 2026-12-30
