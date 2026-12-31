import Def.Tensor.Tensor.Function
import Def.Tensor.Tensor.Tensor.Function_Function
import Def.FunctionFin_Tensor.Tensor_Cons
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.DataMul.eq.MulDataS
import Lemma.Vector.MapMul.eq.MulMapS.of.All_Eq_Mul
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.MapMul.eq.MulMapS.of.All_Eq_Mul)
- [comm](?lemma=Tensor.MulMapS.eq.MapMul.of.All_Eq_Mul)
-/
@[path, comm]
private lemma main
  [Mul α]
  [Mul β]
  {f : α → β}
-- given
  (h_mul : ∀ a b, f (a * b) = f a * f b)
  (A B : Tensor α s) :
-- imply
  (A * B).map f = A.map f * B.map f := by
-- proof
  apply Eq.of.EqDataS
  simp [Tensor.map]
  rw [DataMul.eq.MulDataS]
  apply Vector.MapMul.eq.MulMapS.of.All_Eq_Mul h_mul

@[path, comm]
private lemma ndarray
  [Mul α]
  [Mul β]
  {f : α → β}
-- given
  (h_mul : ∀ a b, f (a * b) = f a * f b)
  (A B : NDArray α s) :
-- imply
  (A * B).map f = A.map f * B.map f := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact h_mul (A.data i) (B.data i)


-- created on 2026-07-29
-- updated on 2026-12-29
