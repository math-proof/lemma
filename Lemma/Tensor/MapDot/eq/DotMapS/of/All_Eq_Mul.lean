import Lemma.Tensor.Einsum.eq.MulGetData_0
import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.GetMap.eq.UFnGet
import Instance.Data.Vector.Basic.Dot
import Instance.LinearAlgebra.Matrix.Matmul
open Tensor Vector


/-- `dot` with a 0-d left factor commutes with a pointwise map `f`. -/
@[path, comm]
private lemma left
  [Mul α] [AddCommMonoid α]
  [Mul β] [AddCancelCommMonoid β]
  {f : α → β}
-- given
  (h_mul : ∀ a b, f (a * b) = f a * f b)
  (A : Tensor α [])
  (B : Tensor α s') :
-- imply
  (A ⬝ᵥ B).map f = (A.map f) ⬝ᵥ (B.map f) := by
-- proof
  simp only [Dot.dot]
  rw [Einsum.eq.MulGetData_0, Einsum.eq.MulGetData_0]
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  simp [Tensor.map, HMul.hMul]
  simp only [GetElem.getElem]
  repeat erw [GetMap.eq.UFnGet.fin]
  simp [HMul.hMul] at h_mul
  rw [h_mul]

@[path, comm]
private lemma ndarray_left
  [Mul α] [AddCommMonoid α]
  [Mul β] [AddCancelCommMonoid β]
  {f : α → β}
-- given
  (h_mul : ∀ a b, f (a * b) = f a * f b)
  (A : NDArray α [])
  (B : NDArray α s') :
-- imply
  (A ⬝ᵥ B).map f = (A.map f) ⬝ᵥ (B.map f) := by
-- proof
  simp only [Dot.dot]
  rw [Einsum.eq.MulGetData_0.ndarray, Einsum.eq.MulGetData_0.ndarray]
  apply congrArg NDArray.mk
  funext i
  exact h_mul (A.data ⟨0, by simp⟩) (B.data i)

-- `dot` with a 0-d right factor commutes with a pointwise map `f`.
/--
attribute generated:
- [path](?lemma=Tensor.MapDot.eq.DotMapS.of.All_Eq_Mul)
- [comm](?lemma=Tensor.DotMapS.eq.MapDot.of.All_Eq_Mul)
-/
@[path, comm]
private lemma main
  [Mul α] [AddCommMonoid α]
  [Mul β] [AddCancelCommMonoid β]
  {f : α → β}
-- given
  (h_mul : ∀ a b, f (a * b) = f a * f b)
  (A : Tensor α (n :: s))
  (B : Tensor α []) :
-- imply
  (A ⬝ᵥ B).map f = (A.map f) ⬝ᵥ (B.map f) := by
-- proof
  simp only [Dot.dot]
  unfold einsum
  simp
  apply Eq.of.EqDataS
  simp [Tensor.map]
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  simp [HMul.hMul]
  simp only [GetElem.getElem]
  repeat erw [GetMap.eq.UFnGet.fin]
  apply h_mul

@[path, comm]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
  [Mul β] [AddCancelCommMonoid β]
  {f : α → β}
-- given
  (h_mul : ∀ a b, f (a * b) = f a * f b)
  (A : NDArray α (n :: s))
  (B : NDArray α []) :
-- imply
  (A ⬝ᵥ B).map f = (A.map f) ⬝ᵥ (B.map f) := by
-- proof
  simp only [Dot.dot]
  unfold NDArray.einsum
  simp
  apply congrArg NDArray.mk
  funext i
  exact h_mul (A.data i) (B.data ⟨0, by simp⟩)


-- created on 2026-08-16
-- updated on 2026-12-13
