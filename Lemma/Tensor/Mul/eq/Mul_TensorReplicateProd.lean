import Lemma.Tensor.DataMul.eq.MulDataS
import Lemma.Tensor.Eq.is.EqDataS
import Instance.HMul.Tensor.Type.Tensor
open Tensor Vector


@[path]
private lemma main
  [Mul α]
-- given
  (X : Tensor α s)
  (δ : α) :
-- imply
  X * δ = X * (⟨List.Vector.replicate s.prod δ⟩ : Tensor α s) := by
-- proof
  conv_lhs => simp [HMul.hMul]
  apply Eq.of.EqDataS
  simp [DataMul.eq.MulDataS]
  ext t
  simp [GetMul.eq.MulGetS.fin]
  simp [HMul.hMul]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X : NDArray α s)
  (δ : α) :
-- imply
  X * δ = X * (⟨Function.replicate s.prod δ⟩ : NDArray α s) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  rfl


-- created on 2025-12-04
-- updated on 2026-12-28
