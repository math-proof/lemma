import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.MapDiv.eq.DivMap.of.All_Eq_Div
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.MapDiv.eq.DivMap.of.All_Eq_Div)
- [comm](?lemma=Tensor.DivMap.eq.MapDiv.of.All_Eq_Div)
-/
@[path, comm]
private lemma main
  [Div α]
  [Div β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a / b) = f a / f b)
  (A : Tensor α s)
  (b : α) :
-- imply
  (A / b).map f = A.map f / f b := by
-- proof
  apply Eq.of.EqDataS
  simp [Tensor.map]
  apply MapDiv.eq.DivMap.of.All_Eq_Div hf

@[path, comm]
private lemma ndarray
  [Div α]
  [Div β]
  {f : α → β}
-- given
  (hf : ∀ a b, f (a / b) = f a / f b)
  (A : NDArray α s)
  (b : α) :
-- imply
  (A / b).map f = A.map f / f b := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact hf (A.data i) b


-- created on 2026-08-16
-- updated on 2026-12-13
