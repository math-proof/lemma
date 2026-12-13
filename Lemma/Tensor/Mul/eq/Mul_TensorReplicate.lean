import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataMul.eq.MulDataS
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Mul.eq.Mul_Replicate
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Mul.eq.Mul_TensorReplicate)
- [comm](?lemma=Tensor.Mul_TensorReplicate.eq.Mul)
-/
@[path, comm]
private lemma main
  [Mul α]
-- given
  (X : Tensor α s)
  (a : α) :
-- imply
  X * a = X * ⟨List.Vector.replicate s.prod a⟩ := by
-- proof
  apply Eq.of.EqDataS
  rw [DataMul.eq.MulData]
  rw [DataMul.eq.MulDataS]
  simp
  apply Mul.eq.Mul_Replicate

@[path, comm]
private lemma ndarray
  [Mul α]
-- given
  (X : NDArray α s)
  (a : α) :
-- imply
  X * a = X * (⟨Function.replicate s.prod a⟩ : NDArray α s) := by
-- proof
  change (⟨X.data * a⟩ : NDArray α s) =
    ⟨X.data * Function.replicate s.prod a⟩
  rfl


-- created on 2025-12-01
-- updated on 2026-12-13
