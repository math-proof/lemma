import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Vector.MapExp.eq.ExpMap.of.All_EqUFnExp_ExpUFn
open Exp Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.MapExp.eq.ExpMap.of.All_EqUFnExp_ExpUFn)
- [comm](?lemma=Tensor.ExpMap.eq.MapExp.of.All_EqUFnExp_ExpUFn)
-/
@[path, comm]
private lemma main
  [Exp α]
  [Exp β]
  {f : α → β}
-- given
  (hf : ∀ x, f (exp x) = exp (f x))
  (X : Tensor α s) :
-- imply
  (exp X).map f = exp (X.map f) := by
-- proof
  apply Eq.of.EqDataS
  simp [Tensor.map]
  rw [DataExp.eq.ExpData]
  apply MapExp.eq.ExpMap.of.All_EqUFnExp_ExpUFn hf

@[path, comm]
private lemma ndarray
  [Exp α]
  [Exp β]
  {f : α → β}
-- given
  (hf : ∀ x, f (exp x) = exp (f x))
  (X : NDArray α s) :
-- imply
  (exp X).map f = exp (X.map f) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact hf (X.data i)


-- created on 2026-07-28
-- updated on 2026-12-13
