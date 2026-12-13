import Instance.Data.Tensor.Defs.Part2
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.GetMap.eq.UFnGet
import Lemma.Vector.GetMap₂.eq.BFnGetS
open Tensor Vector


/-- `(A * B) * C = (A * C) * B` for multiplication by a 0-d tensor. -/
@[path]
private lemma main
  [CommSemigroup α]
-- given
  (A C : Tensor α s)
  (B : Tensor α []) :
-- imply
  A * B * C = A * C * B := by
-- proof
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  dsimp only [Mul.mul, HMul.hMul]
  erw [GetMap₂.eq.BFnGetS.fin]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap₂.eq.BFnGetS.fin]
  apply mul_right_comm

@[path]
private lemma ndarray
  [CommSemigroup α]
-- given
  (A C : NDArray α s)
  (B : NDArray α []) :
-- imply
  A * B * C = A * C * B := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact mul_right_comm (A.data i) (B.data ⟨0, by simp⟩) (C.data i)

/-- `(a * B) * C = (a * C) * B` for scalar left factor. -/
@[path]
private lemma comm_left
  [CommSemigroup α]
-- given
  (a B : α)
  (C : Tensor α s) :
-- imply
  a * B * C = a * C * B := by
-- proof
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  dsimp only [HMul.hMul]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  apply mul_right_comm

@[path]
private lemma ndarray_comm_left
  [CommSemigroup α]
-- given
  (a B : α)
  (C : NDArray α s) :
-- imply
  a * B * C = a * C * B := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact mul_right_comm a B (C.data i)

/-- `(A * B) * b = (A * b) * B` for scalar right factor. -/
@[path]
private lemma comm_right
  [CommSemigroup α]
-- given
  (A : Tensor α s)
  (b B : α) :
-- imply
  A * B * b = A * b * B := by
-- proof
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  dsimp only [HMul.hMul]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  erw [GetMap.eq.UFnGet.fin (i := i)]
  apply mul_right_comm

@[path]
private lemma ndarray_comm_right
  [CommSemigroup α]
-- given
  (A : NDArray α s)
  (b B : α) :
-- imply
  A * B * b = A * b * B := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact mul_right_comm (A.data i) B b


-- created on 2026-08-15
-- updated on 2026-12-13
