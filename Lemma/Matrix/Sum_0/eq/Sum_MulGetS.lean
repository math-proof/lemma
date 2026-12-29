import Lemma.Tensor.Sum_0.eq.Sum_Get
import Lemma.Tensor.ItemGetGetGetDot.eq.Sum_MulItemSGetGetGet
import Instance.Coe.Tensor.Matrix_Fin
import Instance.CoeOut.Tensor_EraseIdxMatmulShape.Tensor
import Instance.Coe.Tensor.Function_Matrix_Fin
import Syntax.Term.Pow_Prod
open Matrix Tensor


/-- Summing the batch axis after matrix multiplication adds the individual head projections. -/
@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
  {h n p d : ℕ}
-- given
  (H : α ^ (h × n × p))
  (W : α ^ (h × p × d)) :
-- imply
  ((H ⬝ W).sum 0 : α ^ (n × d)) =
    ∑ i : Fin h, (H : Fin h → α ^ (n × p))[i] * (W : Fin h → α ^ (p × d))[i] := by
-- proof
  ext j k
  let e : NDArray α [n, d] →+ α := {
    toFun := fun X => ((X.get j).get k).item
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  have hs (b : ℕ) (hb : b = h) (X : α ^ (b × n × d)) :
    X.sum 0 = (cast (congrArg (fun t => α ^ (t × n × d)) hb) X).sum 0 := by
    subst b
    rfl
  change e ((H ⬝ W).sum 0) = _
  erw [hs (h ⊔ h) (sup_idem h) (H ⬝ W)]
  change e ((H ⬝ W : α ^ (h × n × d)).sum 0) = _
  erw [Sum_0.eq.Sum_Get.ndarray, map_sum, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => ItemGetGetGetDot.eq.Sum_MulItemSGetGetGet H W i j k


-- created on 2026-12-29
