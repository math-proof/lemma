import Lemma.Tensor.EqGetStack
import Lemma.Tensor.ItemGetGetGetDot.eq.Sum_MulItemSGetGetGet
import Instance.Coe.Function_Matrix_Fin.Tensor
import Instance.CoeOut.Tensor_MatmulShape.Tensor
import Instance.Coe.Tensor.Function_Matrix_Fin
import Instance.Dot.Tensor.Tensor.Tensor_MatmulShape
import Notation.Infixr.Dot
import Mathlib.Data.Matrix.Mul
import Syntax.Term.Pow_Prod
import Def.FunctionFin_Tensor.Tensor_Cons
open Matrix Tensor


private lemma stack_entry {a : ℕ} {s : List ℕ}
-- given
  (f : Fin a → Torch.Tensor α s) (i : Fin a) :
-- imply
  (Function.Stack f).get i = f[i] :=
-- proof
  rfl

/-- Converting a matrix batch to a tensor preserves each entry. -/
@[path]
private lemma batch_entry {b m n : ℕ}
-- given
  (A : Fin b → α ^ (m × n)) (i : Fin b) (j : Fin m) (t : Fin n) :
-- imply
  ((((A : α ^ [b × m × n]).get i).get j).get t).item = A[i] j t := by
-- proof
  change ((((Function.Stack fun i => (A i : Torch.Tensor α [m, n])).get i).get j).get t).item = _
  erw [stack_entry]
  rfl

/-- The rank-three tensor product multiplies corresponding matrices in each batch. -/
@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
  {b m k n : ℕ}
-- given
  (A : Fin b → α ^ (m × k))
  (B : Fin b → α ^ (k × n)) :
-- imply
  ((A : α ^ [b × m × k]) ⬝ (B : α ^ [b × k × n]) : Fin b → α ^ (m × n)) =
    fun i => A[i] * B[i] := by
-- proof
  funext i
  ext j t
  have h := ItemGetGetGetDot.eq.Sum_MulItemSGetGetGet (A : α ^ [b × m × k]) (B : α ^ [b × k × n]) i j t
  simp only [batch_entry] at h
  exact h


-- created on 2026-12-28
-- updated on 2026-12-30
