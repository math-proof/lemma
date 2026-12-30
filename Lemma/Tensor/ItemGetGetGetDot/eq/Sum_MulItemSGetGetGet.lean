import Instance.CoeOut.Tensor_MatmulShape.Tensor
import Instance.Dot.Tensor.Tensor.Tensor_MatmulShape
import Instance.Coe.Tensor.Tensor
import Notation.Infixr.Dot
import Lemma.Tensor.GetDot.eq.Sum_MulGetS
import Lemma.Tensor.GetBmm.eq.BmmGetS
import Lemma.Tensor.Matmul.as.Bmm
import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Tensor.Tensor
import Def.Tensor.Type
import Lemma.Tensor.Dot.eq.Bmm
import Syntax.Term.Pow_Prod
open Bool Tensor
set_option maxHeartbeats 800000


/-- Entry of a batched matrix product of row-major arrays. -/
private lemma ndarray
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
  have hbatch : (X ⬝ Y : α ^ (b × m × n)) =
      NDArray.bmm (batch_size := [b]) (m := m) (k := k) (n := n) X Y := by
    change cast (congrArg (NDArray α) (show List.matmul_shape [b, m, k] [b, k, n] = [b, m, n] by simp [List.matmul_shape, List.broadcast_shape])) (X.einsum Y) = _
    apply EqCast.of.SEq
    unfold NDArray.einsum
    simp
    apply SEqCast.of.SEq.Eq (by simp [List.matmul_shape, List.broadcast_shape])
    erw [Resize.eq.Cast.of.Eq_Get.ndarray (i := ⟨1, by grind⟩) (by grind)]
    erw [Resize.eq.Cast.of.Eq_Get.ndarray (i := ⟨2, by grind⟩) (by grind)]
    simp [NDArray.tensordot]
    erw [cast_cast, cast_cast, cast_cast, cast_cast]
    refine SEq.trans (Matmul.as.Bmm.ndarray (s := [b]) (m := m) (k := k ⊔ k) (n := n) _ _) ?_
    apply SEqBmmS.of.SEq.SEq.ndarray <;> apply SEqCast.of.Eq <;> simp
  have hrow : (X ⬝ Y : α ^ (b × m × n)).get i =
      (X.get i ⬝ Y.get i : NDArray α [m, n]) := by
    rw [hbatch]
    exact (GetBmm.eq.BmmGetS.ndarray (bz := []) (m := m) (k := k) (n := n) X Y i).trans
      (Dot.eq.Bmm.ndarray (X.get i) (Y.get i)).symm
  let φ : NDArray α [] →+ α := {
    toFun := NDArray.item
    map_zero' := rfl
    map_add' := fun _ _ => rfl
  }
  rw [hrow]
  exact (congrArg φ (GetDot.eq.Sum_MulGetS.ndarray (X.get i) (Y.get i) j t)).trans (map_sum φ _ _)

/-- Entry of a batched matrix product, summed over the shared dimension. -/
@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
  {b m k n : ℕ}
-- given
  (X : α ^ [b × m × k])
  (Y : α ^ [b × k × n])
  (i : Fin b) (j : Fin m) (t : Fin n) :
-- imply
  ((((X ⬝ Y : α ^ [b × m × n]).get i).get j).get t).item =
    ∑ s : Fin k, (((X.get i).get j).get s).item * (((Y.get i).get s).get t).item := by
-- proof
  have entry {u v w : ℕ} (Z : α ^ (u × v × w)) (x : Fin u) (y : Fin v) (z : Fin w) :
    (((Z.get x).get y).get z).item = Z.toTorch.data (x, y, z, PUnit.unit) := by
    apply congrArg Z.data
    apply Fin.ext
    change x.val * (v * (w * 1)) + (y.val * (w * 1) + (z.val * 1 + 0)) =
      0 + 1 * z.val + w * 1 * y.val + v * (w * 1) * x.val
    ac_rfl
  have convert_cast {s s' : List ℕ} (h : s = s') (Z : NDArray α s) :
    cast (congrArg (Torch.Tensor α) h) Z.toTorch = (cast (congrArg (NDArray α) h) Z).toTorch := by
    subst s'
    rfl
  have hprod : (X ⬝ Y : α ^ [b × m × n]) =
    (X.toNDArray ⬝ Y.toNDArray : α ^ (b × m × n)).toTorch :=
    convert_cast (by simp [List.matmul_shape, List.broadcast_shape]) (X.toNDArray.einsum Y.toNDArray)
  rw [hprod]
  have h := ndarray X.toNDArray Y.toNDArray i j t
  simp only [entry] at h
  simp only [NDArray.toTorch, Torch.Tensor.toNDArray, Equiv.symm_apply_apply] at h
  exact h


-- created on 2026-12-28
-- updated on 2026-12-30
