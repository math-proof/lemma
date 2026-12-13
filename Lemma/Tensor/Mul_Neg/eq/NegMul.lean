import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataMul.eq.MulDataS
import Lemma.Tensor.DataNeg.eq.NegData
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Mul_Neg.eq.NegMul
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.Mul_Neg.eq.NegMul)
- [comm](?lemma=Tensor.NegMul.eq.Mul_Neg)
-/
@[path, comm]
private lemma main
  [Mul α] [HasDistribNeg α]
-- given
  (X Y : Tensor α s) :
-- imply
  X * -Y = -(X * Y) := by
-- proof
  apply Eq.of.EqDataS
  rw [DataMul.eq.MulDataS]
  rw [DataNeg.eq.NegData]
  rw [Vector.Mul_Neg.eq.NegMul]
  rw [DataNeg.eq.NegData]
  rw [DataMul.eq.MulDataS]

@[path, comm]
private lemma ndarray
  [Mul α] [HasDistribNeg α]
-- given
  (X Y : NDArray α s) :
-- imply
  X * -Y = -(X * Y) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact mul_neg (X.data i) (Y.data i)

@[path, comm]
private lemma scalar
  [Mul α] [HasDistribNeg α]
-- given
  (X : Tensor α s)
  (a : α) :
-- imply
  X * -a = -(X * a) := by
-- proof
  apply Eq.of.EqDataS
  rw [DataMul.eq.MulData]
  rw [Vector.Mul_Neg.eq.NegMul.scalar]
  rw [DataNeg.eq.NegData]
  rw [DataMul.eq.MulData]

@[path, comm]
private lemma ndarray_scalar
  [Mul α] [HasDistribNeg α]
-- given
  (X : NDArray α s)
  (a : α) :
-- imply
  X * -a = -(X * a) := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact mul_neg (X.data i) a


-- created on 2026-09-02
-- updated on 2026-12-13
