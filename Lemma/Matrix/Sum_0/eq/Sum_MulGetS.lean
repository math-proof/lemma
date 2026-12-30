import Lemma.Tensor.Sum_0.eq.Sum_Get
import Lemma.Tensor.ItemGetGetGetDot.eq.Sum_MulItemSGetGetGet
import Instance.Coe.Tensor.Matrix_Fin
import Instance.CoeOut.Tensor_EraseIdxMatmulShape.Tensor
import Instance.Coe.Tensor.Function_Matrix_Fin
import Instance.Dot.Tensor.Tensor.Tensor_MatmulShape
import Instance.Data.Tensor.Tensor
import Def.Tensor.Tensor
import Def.Tensor.Tensor_EraseIdx.Nat
import Def.Tensor.Tensor_Tail.FinLength
import Def.Tensor.Type
import Def.ListNat.ListNat.ListNat
import Syntax.Term.Pow_Prod
open Matrix Tensor


private lemma finProdFinEquiv_val {m n : ℕ}
-- given
  (i : Fin m) (j : Fin n) :
-- imply
  (finProdFinEquiv (i, j)).val = j.val + n * i.val :=
-- proof
  rfl

private lemma item_get3 {b m k : ℕ}
-- given
  (X : Torch.Tensor α [b, m, k]) (i : Fin b) (j : Fin m) (s : Fin k) :
-- imply
  (((X.get i).get j).get s).item =
    (((X.toNDArray.get i).get j).get s).item := by
-- proof
  simp [Torch.Tensor.get, NDArray.get, NDArray.toVector, Torch.Tensor.toNDArray,
    Torch.Tensor.item, NDArray.item]
  apply congrArg X.data
  apply (List.equivFin [b, m, k]).injective
  erw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp [List.prod_cons, List.prod_nil]
  have hk : ([k].equivFin (s, PUnit.unit)).val = s.val := by
    conv_lhs => unfold List.equivFin
    erw [Equiv.trans_apply, Equiv.prodCongr_apply]
    dsimp
    change (([].equivFin PUnit.unit).val + 1 * s.val) = s.val
    simp [List.equivFin]
  have hm : ([m, k].equivFin (j, s, PUnit.unit)).val = j.val * k + s.val := by
    conv_lhs => unfold List.equivFin
    erw [Equiv.trans_apply, Equiv.prodCongr_apply]
    dsimp
    erw [finProdFinEquiv_val, hk]
    ring
  change ([b, m, k].equivFin (i, (j, (s, PUnit.unit)))).val =
    i.val * (m * k) + (j.val * k + s.val)
  conv_lhs => unfold List.equivFin
  erw [Equiv.trans_apply, Equiv.prodCongr_apply]
  dsimp
  erw [finProdFinEquiv_val, hm]
  ring

private lemma item_sum_get
  [Mul α] [AddCommMonoid α]
  {h n p d : ℕ}
-- given
  (H : α ^ (h × n × p))
  (W : α ^ (h × p × d))
  (j : Fin n)
  (k : Fin d) :
-- imply
  ((((H ⬝ W).sum 0).get j).get k).item =
    ((((H ⬝ W).sum 0).toNDArray.get j).get k).item := by
-- proof
  simp [Torch.Tensor.get, Torch.Tensor.item, Torch.Tensor.toNDArray, NDArray.get,
    NDArray.toVector, NDArray.item]
  apply congrArg ((H ⬝ W).sum 0).data
  apply (List.equivFin (([h, n, p].matmul_shape [h, p, d]).eraseIdx 0)).injective
  erw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp [List.matmul_shape, List.broadcast_shape, List.prod_cons, List.prod_nil]
  have hk : ([d].equivFin (k, PUnit.unit)).val = k.val := by
    conv_lhs => unfold List.equivFin
    erw [Equiv.trans_apply, Equiv.prodCongr_apply]
    dsimp
    change (([].equivFin PUnit.unit).val + 1 * k.val) = k.val
    simp [List.equivFin]
  change ((([h, n, p].matmul_shape [h, p, d]).eraseIdx 0).equivFin (j, (k, PUnit.unit))).val =
    j.val * d + k.val
  simp [List.matmul_shape, List.broadcast_shape]
  conv_lhs => unfold List.equivFin
  erw [Equiv.trans_apply, Equiv.prodCongr_apply]
  dsimp
  erw [finProdFinEquiv_val, hk]
  ring

private lemma toNDArray_sum_dot
  [Mul α] [AddCommMonoid α]
  {h n p d : ℕ}
-- given
  (H : α ^ (h × n × p))
  (W : α ^ (h × p × d)) :
-- imply
  ((H ⬝ W).sum 0).toNDArray = (H ⬝ W).toNDArray.sum 0 := by
-- proof
  apply congrArg NDArray.mk
  funext t
  simp [Torch.Tensor.sum, Torch.Tensor.toNDArray]
  rfl

private lemma toNDArray_cast {s s' : List ℕ}
-- given
  (h : s = s') (A : Torch.Tensor α s) :
-- imply
  (cast (congrArg (Torch.Tensor α) h) A).toNDArray =
    cast (congrArg (NDArray α) h) A.toNDArray := by
-- proof
  subst h
  rfl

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
  have hs (b : ℕ) (hb : b = h) (X : NDArray α [b, n, d]) :
    X.sum 0 = (cast (congrArg (fun t => NDArray α [t, n, d]) hb) X).sum 0 := by
    subst b
    rfl
  change ((((H ⬝ W).sum 0).get j).get k).item = _
  rw [item_sum_get, toNDArray_sum_dot]
  let HW : NDArray α [h ⊔ h, n, d] := (H ⬝ W).toNDArray
  have hshape : ((H ⬝ W).toNDArray.sum 0 : NDArray α [n, d]) = HW.sum 0 := rfl
  erw [hshape, hs (h ⊔ h) (sup_idem h) HW]
  let A : NDArray α [h, n, d] := cast (congrArg (fun t => NDArray α [t, n, d]) (sup_idem h)) HW
  change e (A.sum 0) = _
  erw [Sum_0.eq.Sum_Get.ndarray, map_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((A.get i).get j).get k).item =
    (((H : Fin h → α ^ (n × p))[i] * (W : Fin h → α ^ (p × d))[i]) j k)
  have hA : A = (H ⬝ W : α ^ (h × n × d)).toNDArray := by
    dsimp [A, HW]
    exact (toNDArray_cast (by simp [List.matmul_shape, List.broadcast_shape]) (H ⬝ W)).symm
  rw [hA, ← item_get3]
  rw [ItemGetGetGetDot.eq.Sum_MulItemSGetGetGet H W i j k]
  rw [Matrix.mul_apply]
  rfl


-- created on 2026-12-29
-- updated on 2026-12-30
