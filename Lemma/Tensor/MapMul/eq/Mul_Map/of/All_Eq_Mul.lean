import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Eq.is.All_EqGetS
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.MapMul.eq.Mul_Map.of.All_Eq_Mul)
- [comm](?lemma=Tensor.Mul_Map.eq.MapMul.of.All_Eq_Mul)
-/
@[path, comm]
private lemma main
  [Mul α] [Mul β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a * b) = f a * f b)
  (a : α)
  (A : Tensor α s) :
-- imply
  (a * A).map f = f a * A.map f := by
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
  (a : α)
  (A : NDArray α s) :
-- imply
  (a * A).map f = f a * A.map f := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact hf a (A.data i)


-- created on 2026-08-17
-- updated on 2026-12-13
