import Lemma.Tensor.DataAdd.eq.AddData
import Lemma.Tensor.DataExp.eq.ExpData
import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Vector.ExpAdd.eq.MulExpS
open Exp Tensor Vector


@[path]
private lemma main
  [Exp α]
-- given
  (A B : Tensor α s) :
-- imply
  exp (A + B) = exp A * exp B := by
-- proof
  apply Eq.of.EqDataS
  simp [DataExp.eq.ExpData]
  simp [DataAdd.eq.AddDataS]
  simp [DataMul.eq.MulDataS]
  simp [ExpAdd.eq.MulExpS]
  simp [DataExp.eq.ExpData]

@[path]
private lemma ndarray
  [Exp α]
-- given
  (A B : NDArray α s) :
-- imply
  exp (A + B) = exp A * exp B := by
-- proof
  apply congrArg NDArray.mk
  exact Vector.ExpAdd.eq.MulExpS.fun A.data B.data

@[path]
private lemma scalar
  [Exp α]
-- given
  (X : Tensor α s)
  (a : α) :
-- imply
  exp (X + a) = exp X * exp a := by
-- proof
  apply Eq.of.EqDataS
  simp [DataExp.eq.ExpData]
  simp [DataAdd.eq.AddData]
  simp [DataMul.eq.MulData]
  simp [DataExp.eq.ExpData]
  simp [ExpAdd.eq.MulExpS.scalar]

@[path]
private lemma ndarray_scalar
  [Exp α]
-- given
  (X : NDArray α s)
  (a : α) :
-- imply
  exp (X + a) = exp X * exp a := by
-- proof
  apply congrArg NDArray.mk
  exact Vector.ExpAdd.eq.MulExpS.fun_scalar X.data a


-- created on 2025-12-01
-- updated on 2026-12-13
