import Lemma.Tensor.Det.eq.DetToMatrix
import Lemma.Tensor.Mul
import Lemma.Tensor.MulStack.eq.Stack_Mul
import Lemma.Tensor.Prod_0.eq.Prod_Get
import Def.FunctionFin_Tensor.Tensor_Cons
open Tensor
set_option maxHeartbeats 200000


@[path]
private lemma main
  [CommRing α]
-- given
  (a : Tensor α [n])
  (X : Tensor α [n, n]) :
-- imply
  ((([_ < n] a) * X).det : Tensor α []) = a.prod * id (α := Tensor α []) X.det := by
-- proof
  let ai (i : Fin n) : Tensor α [] := id (α := Tensor α []) a[i]
  erw [MulStack.eq.Stack_Mul.fin X (fun _ : Fin n => a)]
  let Y : Tensor α [n, n] := [i < n] (a * id (α := Tensor α [n]) X[i])
  have h_mat : Y.toMatrix = (Matrix.of fun i j => Mul.mul (ai j) (X.toMatrix i j)) := by
    ext i j
    simp [Tensor.toMatrix]
    have hrow := EqGetStack.fin (fun i : Fin n => a * id (α := Tensor α [n]) X[i]) i
    have hcell := GetMul.eq.MulGetS a (id (α := Tensor α [n]) X[i]) j
    apply Eq.trans (congrArg (fun t : Tensor α [n] => (t[j] : Tensor α [])) hrow)
    apply Eq.trans (by convert hcell)
    apply Eq.of.EqDataS
    simp [HMul.hMul, Mul.mul]
    congr 1
  apply Eq.trans (Det.eq.DetToMatrix Y)
  rw [h_mat]
  apply Eq.trans (Matrix.det_mul_row ai X.toMatrix)
  have h_prod : a.prod = ∏ i : Fin n, ai i := by
    apply Eq.trans (Prod_0.eq.Prod_Get a)
    congr
  rw [← h_prod]
  rw [Det.eq.DetToMatrix X]
  erw [Tensor.Mul]
  rfl

@[path]
private lemma ndarray
  [CommRing α]
-- given
  (a : NDArray α [n])
  (X : NDArray α [n, n]) :
-- imply
  ((NDArray.Stack n (fun _ : Fin n => a) * X).det : NDArray α []) =
    a.prod * id (α := NDArray α []) X.det := by
-- proof
  let ai (i : Fin n) : NDArray α [] := id (α := NDArray α []) a[i]
  erw [MulStack.eq.Stack_Mul.ndarray_fin X (fun _ : Fin n => a)]
  let Y : NDArray α [n, n] := [i : n] (a * id (α := NDArray α [n]) X[i])
  have hget : ∀ (Z : NDArray α [n, n]) (i j : Fin n), Z[i][j] = Z.toMatrix i j := by
    intro Z i j
    apply ndarray_data_injective
    funext k
    fin_cases k
    simp [NDArray.toMatrix, GetElem.getElem, NDArray.get, NDArray.toVector, List.tail_cons,
      List.prod_cons, List.prod_nil]
  have h_mat : Y.toMatrix = (Matrix.of fun i j => Mul.mul (ai j) (X.toMatrix i j)) := by
    funext i j
    apply Eq.trans (hget Y i j).symm
    have hrow := EqGetStack.ndarray (fun i : Fin n => a * id (α := NDArray α [n]) X[i]) i
    have hcell := GetMul.eq.MulGetS.ndarray a (id (α := NDArray α [n]) X[i]) j
    apply Eq.trans (congrArg (fun t : NDArray α [n] => (t[j] : NDArray α [])) hrow)
    apply Eq.trans (by convert hcell)
    apply congrArg₂ Mul.mul
    · rfl
    · exact hget X i j
  apply Eq.trans (Det.eq.DetToMatrix.ndarray Y)
  rw [h_mat]
  apply Eq.trans (Matrix.det_mul_row ai X.toMatrix)
  have h_prod : a.prod = ∏ i : Fin n, ai i := by
    apply Eq.trans (Prod_0.eq.Prod_Get.ndarray a)
    congr
  rw [← h_prod]
  rw [Det.eq.DetToMatrix.ndarray X]
  erw [Tensor.Mul.ndarray]
  rfl


-- created on 2022-01-15
-- updated on 2026-12-31
