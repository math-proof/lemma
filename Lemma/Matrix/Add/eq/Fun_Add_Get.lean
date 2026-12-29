import Instance.Coe.Tensor.Tensor_Cons
import Instance.Coe.Function_Matrix_Fin.Tensor
import Instance.Coe.Matrix_Fin.Tensor
import Instance.Add.Tensor
import Syntax.Term.Pow_Prod
import Initialize.Tactic.Attr.Basic
open Matrix


/-- Broadcasting a matrix over a batch adds it to every matrix in that batch. -/
@[path]
private lemma main
  [Add α]
  {b m n : ℕ}
-- given
  (A : α ^ (m × n))
  (B : Fin b → α ^ (m × n)) :
-- imply
  ((A : Torch.Tensor α [m, n]) : α ^ [b × m × n]) + (B : α ^ [b × m × n]) =
    ((fun i : Fin b => A + B[i]) : α ^ [b × m × n]) :=
-- proof
  rfl


-- created on 2026-12-28
-- updated on 2026-12-29
