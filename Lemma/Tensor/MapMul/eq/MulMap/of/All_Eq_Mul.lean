import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Eq.is.All_EqGetS
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.MapMul.eq.MulMap.of.All_Eq_Mul)
- [comm](?lemma=Tensor.MulMap.eq.MapMul.of.All_Eq_Mul)
-/
@[path, comm]
private lemma main
  [Mul α] [Mul β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a * b) = f a * f b)
  (A : Tensor α s)
  (b : α) :
-- imply
  (A * b).map f = A.map f * f b := by
-- proof
  apply Eq.of.EqDataS
  apply Eq.of.All_EqGetS.fin
  intro i
  simp [Tensor.map, HMul.hMul]
  apply hf

@[path, comm]
private lemma ndarray
  [Mul α] [Mul β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a * b) = f a * f b)
  (A : NDArray α s)
  (b : α) :
-- imply
  (A * b).map f = A.map f * f b := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact hf (A.data i) b


-- created on 2026-08-17
-- updated on 2026-12-13
