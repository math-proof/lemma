import Lemma.Vector.EqNeg0'0
import Instance.Data.Tensor.Tensor
open Vector Tensor


@[path]
private lemma main
  [AddGroupWithOne α]
  {s : List ℕ} :
-- imply
  -((0 : ℕ) : Tensor α s) = 0 := by
-- proof
  apply Eq.of.EqDataS
  rw [DataNeg.eq.NegData]
  rw [EqData0'0]
  apply EqNeg0'0

@[path]
private lemma ndarray
  [AddGroupWithOne α]
  {s : List ℕ} :
-- imply
  -((0 : ℕ) : NDArray α s) = 0 := by
-- proof
  apply congrArg NDArray.mk
  funext i
  show -NatCast.natCast (0 : ℕ) = (0 : α)
  simp


-- created on 2026-09-04
-- updated on 2026-11-30
