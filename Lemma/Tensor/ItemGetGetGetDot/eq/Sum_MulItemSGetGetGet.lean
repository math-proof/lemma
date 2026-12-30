import Instance.CoeOut.Tensor_MatmulShape.Tensor
import Instance.Dot.Tensor.Tensor.Tensor_MatmulShape
import Notation.Infixr.Dot
import Def.Tensor.Type
import Def.Tensor.Tensor_Tail.FinLength
import Syntax.Term.Pow_Prod
import Mathlib.Algebra.BigOperators.Fin


/-- Entry of a batched matrix product, summed over the shared dimension. -/
@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
  {b m k n : ℕ}
-- given
  (X : α ^ (b × m × k))
  (Y : α ^ (b × k × n))
  (i : Fin b) (j : Fin m) (t : Fin n) :
-- imply
  ((((X ⬝ Y : α ^ (b × m × n)).get i).get j).get t).item =
    ∑ s : Fin k, (((X.get i).get j).get s).item * (((Y.get i).get s).get t).item := by
-- proof
  have data_cast {s r : List ℕ} (h : s = r) (Z : Torch.Tensor α s) (u : r.Size) :
    (cast (congrArg (Torch.Tensor α) h) Z).data u = Z.data (cast (congrArg List.Size h.symm) u) := by
    subst r
    rfl
  have coords_cast {s r : List ℕ} (h : s = r) (u : r.Size) :
    Torch.Tensor.matmul.coords s (cast (congrArg List.Size h.symm) u) = Torch.Tensor.matmul.coords r u := by
    subst r
    rfl
  simp only [Torch.Tensor.get, Torch.Tensor.item, List.tail_cons]
  have hshape : List.matmul_shape [b, m, k] [b, k, n] = [b, m, n] := by simp [List.matmul_shape, List.broadcast_shape]
  rw [data_cast hshape]
  simp [Dot.dot, Torch.Tensor.einsum]
  change Torch.Tensor.matmul.contract X Y k
    (Torch.Tensor.matmul.coords _ (cast (congrArg List.Size hshape.symm) (i, j, t, PUnit.unit))) = _
  erw [coords_cast hshape (i, j, t, PUnit.unit)]
  simp [Torch.Tensor.matmul.contract, List.sum_ofFn, Torch.Tensor.matmul.coords, Torch.Tensor.matmul.read]


-- created on 2026-12-28
-- updated on 2026-12-30
