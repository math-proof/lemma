import Lemma.Tensor.DataDiv.eq.DivData
import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataMul.eq.Mul_Data
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Lemma.Tensor.Mul.eq.Mul_GetData_0
import Lemma.Vector.EqDivMul.of.Ne_0
open Tensor Vector


private lemma NeGetData_0.of.Ne_0
  [Zero α]
  {A : Tensor α []}
-- given
  (h : A ≠ 0) :
-- imply
  A.data[0] ≠ 0 := by
-- proof
  intro h0
  apply h
  apply Eq.of.EqDataS
  apply Eq.of.All_EqGetS.fin
  intro i
  have hi : i.val = 0 := by
    have := i.isLt
    simp only [List.prod_nil] at this
    exact Nat.lt_one_iff.mp this
  have hi' : i = ⟨0, by simp [List.prod_nil]⟩ := Fin.eq_of_val_eq hi
  subst hi'
  rw [EqData0'0]
  rwa [EqGet0_0.fin]

private lemma ndarray_NeGetData_0
  [Zero α]
  {A : NDArray α []}
-- given
  (h : A ≠ 0) :
-- imply
  A.data ⟨0, by simp⟩ ≠ 0 := by
-- proof
  intro h0
  apply h
  cases A with
  | mk AData =>
    congr 1
    funext i
    have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
    subst hi
    exact h0

@[path]
private lemma left
  [CommMonoidWithZero α]
  [Div α]
  [MulDivCancelClass α]
  {A : Tensor α []}
-- given
  (h : A ≠ 0)
  (B : Tensor α s) :
-- imply
  A.data[0] * B / A = B := by
-- proof
  have ha := NeGetData_0.of.Ne_0 h
  apply Eq.of.EqDataS
  rw [DataDiv.eq.DivData]
  rw [DataMul.eq.Mul_Data]
  rw [Vector.EqDivMul.of.Ne_0.left ha]

@[path]
private lemma ndarray_left
  [CommMonoidWithZero α]
  [Div α]
  [MulDivCancelClass α]
  {A : NDArray α []}
-- given
  (h : A ≠ 0)
  (B : NDArray α s) :
-- imply
  A.data ⟨0, by simp⟩ * B / A = B := by
-- proof
  have ha := ndarray_NeGetData_0 h
  change (⟨A.data ⟨0, by simp⟩ * B.data / A.data ⟨0, by simp⟩⟩ : NDArray α s) = B
  congr 1
  exact Vector.EqDivMul.of.Ne_0.fun_left ha B.data

@[path]
private lemma main
  [MonoidWithZero α]
  [Div α]
  [MulDivCancelClass α]
  {A : Tensor α []}
-- given
  (h : A ≠ 0)
  (B : Tensor α s) :
-- imply
  B * A / A = B := by
-- proof
  have ha := NeGetData_0.of.Ne_0 h
  rw [Mul.eq.Mul_GetData_0]
  apply Eq.of.EqDataS
  rw [DataDiv.eq.DivData]
  rw [DataMul.eq.MulData]
  rw [Vector.EqDivMul.of.Ne_0 ha]

@[path]
private lemma ndarray
  [MonoidWithZero α]
  [Div α]
  [MulDivCancelClass α]
  {A : NDArray α []}
-- given
  (h : A ≠ 0)
  (B : NDArray α s) :
-- imply
  B * A / A = B := by
-- proof
  have ha := ndarray_NeGetData_0 h
  rw [Mul.eq.Mul_GetData_0.ndarray]
  change (⟨B.data * A.data ⟨0, by simp⟩ / A.data ⟨0, by simp⟩⟩ : NDArray α s) = B
  congr 1
  exact Vector.EqDivMul.of.Ne_0.fun ha B.data


-- created on 2026-08-16
-- updated on 2026-12-12
