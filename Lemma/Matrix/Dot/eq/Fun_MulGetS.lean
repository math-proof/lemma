import Lemma.Tensor.EqGetStack
import Lemma.Tensor.ItemGetGetGetDot.eq.Sum_MulItemSGetGetGet
import Instance.Coe.Function_Matrix_Fin.Tensor
import Instance.CoeOut.Tensor_MatmulShape.Tensor
import Instance.Coe.Tensor.Function_Matrix_Fin
import Notation.Infixr.Dot
import Mathlib.Data.Matrix.Mul
import Syntax.Term.Pow_Prod
open Matrix Tensor


private lemma stack_entry {a : ℕ} {s : List ℕ}
-- given
  (f : Fin a → NDArray α s) (i : Fin a) :
-- imply
  (NDArray.Stack a f).get i = f[i] :=
-- proof
  EqGetStack.ndarray f i

/-- Converting a matrix batch to a tensor preserves each entry. -/
@[path]
private lemma batch_entry {b m n : ℕ}
-- given
  (A : Fin b → α ^ (m × n)) (i : Fin b) (j : Fin m) (t : Fin n) :
-- imply
  ((((A : α ^ (b × m × n)).get i).get j).get t).item = A[i] j t := by
-- proof
  change (((NDArray.Stack b (fun i => NDArray.Stack m fun j =>
    NDArray.Stack n fun k => (A i j k : NDArray α []))).get i).get j |>.get t).item = _
  erw [stack_entry, stack_entry, stack_entry]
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
  ((A : α ^ (b × m × k)) ⬝ (B : α ^ (b × k × n)) : Fin b → α ^ (m × n)) =
    fun i => A[i] * B[i] := by
-- proof
  funext i
  ext j t
  have h := ItemGetGetGetDot.eq.Sum_MulItemSGetGetGet (A : α ^ (b × m × k)) (B : α ^ (b × k × n)) i j t
  simp only [batch_entry] at h
  exact h


-- created on 2026-12-28
-- updated on 2026-12-29
