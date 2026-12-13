import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataMul.eq.MulDataS
import Lemma.Tensor.DataNeg.eq.NegData
import Lemma.Tensor.Mul
import Lemma.Vector.NegMul.eq.MulNeg
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.NegMul.eq.MulNeg)
- [comm](?lemma=Tensor.MulNeg.eq.NegMul)
-/
@[path, comm]
private lemma main
  [Mul α] [HasDistribNeg α]
-- given
  (X Y : Tensor α s) :
-- imply
  -(X * Y) = -X * Y := by
-- proof
  apply Eq.of.EqDataS
  rw [DataNeg.eq.NegData]
  rw [DataMul.eq.MulDataS]
  rw [Vector.NegMul.eq.MulNeg]
  rw [DataMul.eq.MulDataS]
  rw [DataNeg.eq.NegData]

@[path, comm]
private lemma ndarray
  [Mul α] [HasDistribNeg α]
-- given
  (X Y : NDArray α s) :
-- imply
  -(X * Y) = -X * Y := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact (neg_mul (X.data i) (Y.data i)).symm

@[path, comm]
private lemma scalar
  [Mul α] [HasDistribNeg α]
-- given
  (X : Tensor α s)
  (a : α) :
-- imply
  -(X * a) = -X * a := by
-- proof
  apply Eq.of.EqDataS
  rw [DataNeg.eq.NegData]
  rw [DataMul.eq.MulData]
  rw [Vector.NegMul.eq.MulNeg.scalar]
  rw [DataMul.eq.MulData]
  rw [DataNeg.eq.NegData]

@[path, comm]
private lemma ndarray_scalar
  [Mul α] [HasDistribNeg α]
-- given
  (X : NDArray α s)
  (a : α) :
-- imply
  -(X * a) = -X * a := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact (neg_mul (X.data i) a).symm

@[path, comm]
private lemma nil
  [Mul α] [HasDistribNeg α]
-- given
  (X Y : Tensor α []) :
-- imply
  -(X * Y) = -X * Y := by
-- proof
  refine (congrArg Neg.neg (Tensor.Mul X Y)).trans ?_
  refine Eq.trans ?_ (Tensor.Mul (-X) Y).symm
  apply Eq.of.EqDataS
  simp [Mul.mul, Neg.neg]
  exact Vector.NegMul.eq.MulNeg X.data Y.data

@[path, comm]
private lemma ndarray_nil
  [Mul α] [HasDistribNeg α]
-- given
  (X Y : NDArray α []) :
-- imply
  -(X * Y) = -X * Y := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact (neg_mul (X.data i) (Y.data ⟨0, by simp [List.prod]⟩)).symm


-- created on 2026-01-02
-- updated on 2026-12-13
