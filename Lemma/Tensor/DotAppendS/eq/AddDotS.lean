import Lemma.Tensor.Dot.eq.TensorDotDataS
import Lemma.Tensor.GetDot.eq.Sum_MulGetS
import Lemma.Tensor.GetAdd.eq.AddGetS
import Lemma.Vector.DotAppendS.eq.AddDotS
open Tensor Vector


@[path]
private lemma main
  [Mul α] [AddCommMonoid α]
-- given
  (A C : Tensor α [n])
  (B D : Tensor α [m]) :
-- imply
  Tensor.vstack A B ⬝ᵥ Tensor.vstack C D = id (α := Tensor α []) (A ⬝ᵥ C) + id (α := Tensor α []) (B ⬝ᵥ D) := by
-- proof
  simp only [id]
  rw [Dot.eq.TensorDotDataS]
  rw [Dot.eq.TensorDotDataS A C]
  rw [Dot.eq.TensorDotDataS B D]
  apply Eq.of.EqDataS
  apply Vector.Eq.of.All_EqGetS.fin
  intro i
  fin_cases i
  simp [List.Vector.get]
  change (Tensor.vstack A B).data ⬝ᵥ (Tensor.vstack C D).data = A.data ⬝ᵥ C.data + B.data ⬝ᵥ D.data
  rw [AddDotS.eq.DotAppendS A.data C.data B.data D.data]
  rw [Vector.Dot.eq.SumMul]
  rw [Vector.Dot.eq.SumMul (A.data ++ B.data) (C.data ++ D.data)]
  apply Sum.of.SEq
  exact SEqMulS.of.SEq.SEq (DataAppend.as.AppendDataS A B) (DataAppend.as.AppendDataS C D)

@[path]
private lemma ndarray
  [Mul α] [AddCommMonoid α]
-- given
  (A C : NDArray α [n])
  (B D : NDArray α [m]) :
-- imply
  NDArray.vstack A B ⬝ᵥ NDArray.vstack C D = id (α := NDArray α []) (A ⬝ᵥ C) + id (α := NDArray α []) (B ⬝ᵥ D) := by
-- proof
  simp only [id]
  rw [Dot.eq.SumMul__0.ndarray]
  rw [Dot.eq.SumMul__0.ndarray A C]
  rw [Dot.eq.SumMul__0.ndarray B D]
  rw [Sum_0.eq.Sum_Get.ndarray]
  rw [Sum_0.eq.Sum_Get.ndarray (A * C)]
  rw [Sum_0.eq.Sum_Get.ndarray (B * D)]
  rw [Fin.sum_univ_add]
  refine congrArg₂ (· + ·) ?_ ?_
  ·
    apply Finset.sum_congr rfl
    intro i _
    rw [GetMul.eq.MulGetS.ndarray]
    have hA := GetAppend.eq.Get.of.Lt.ndarray (A := A) (B := B) i.isLt
    have hC := GetAppend.eq.Get.of.Lt.ndarray (A := C) (B := D) i.isLt
    simp [GetElem.getElem, Fin.castAdd] at hA hC ⊢
    rw [hA, hC]
    exact (GetMul.eq.MulGetS.ndarray A C i).symm
  ·
    apply Finset.sum_congr rfl
    intro i _
    rw [GetMul.eq.MulGetS.ndarray]
    have hB := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := A) (B := B)
      (Nat.le_add_right n (i : ℕ)) (Nat.add_lt_add_left i.isLt n)
    have hD := GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := C) (B := D)
      (Nat.le_add_right n (i : ℕ)) (Nat.add_lt_add_left i.isLt n)
    simp [GetElem.getElem, Fin.natAdd] at hB hD ⊢
    rw [hB, hD]
    exact (GetMul.eq.MulGetS.ndarray B D i).symm

/--
Vector–matrix product of two row-block appends.
-/
@[path]
private lemma vm
  [Mul α] [AddCommMonoid α]
-- given
  (x : Tensor α [n])
  (y : Tensor α [m])
  (P : Tensor α [n, k])
  (Q : Tensor α [m, k]) :
-- imply
  Tensor.vstack x y ⬝ᵥ Tensor.vstack P Q = id (α := Tensor α [k]) (x ⬝ᵥ P) + id (α := Tensor α [k]) (y ⬝ᵥ Q) := by
-- proof
  apply @Tensor.Eq.of.All_EqGetS.fin
  intro j
  trans (id (α := Tensor α [k]) (x ⬝ᵥ P))[j] + (id (α := Tensor α [k]) (y ⬝ᵥ Q))[j]
  ·
    apply (GetDot.eq.Sum_MulGetS.une _ _ j).trans
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin n, (Tensor.vstack x y)[Fin.castAdd m i] * id (α := Tensor α []) (Tensor.vstack P Q)[Fin.castAdd m i][j]) = ∑ i : Fin n, x[i] * id (α := Tensor α []) P[i][j] := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg₂ (fun (a b : Tensor α []) => id (α := Tensor α []) a * b)
      ·
        simpa [GetElem.getElem, Fin.castAdd] using GetAppend.eq.Get.of.Lt (A := x) (B := y) i.isLt
      ·
        apply congrArg (fun t : Tensor α [k] => (t[j] : Tensor α []))
        simpa [GetElem.getElem, Fin.castAdd] using GetAppend.eq.Get.of.Lt (A := P) (B := Q) i.isLt
    have h2 : (∑ i : Fin m, (Tensor.vstack x y)[Fin.natAdd n i] * id (α := Tensor α []) (Tensor.vstack P Q)[Fin.natAdd n i][j]) = ∑ i : Fin m, y[i] * id (α := Tensor α []) Q[i][j] := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg₂ (fun (a b : Tensor α []) => id (α := Tensor α []) a * b)
      ·
        simpa [GetElem.getElem, Fin.natAdd, Nat.add_sub_cancel_left] using GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := x) (B := y) (Nat.le_add_right n (i : ℕ)) (Nat.add_lt_add_left i.isLt n)
      ·
        apply congrArg (fun t : Tensor α [k] => (t[j] : Tensor α []))
        simpa [GetElem.getElem, Fin.natAdd, Nat.add_sub_cancel_left] using GetAppend.eq.Get_Sub.of.GtAdd.Ge (A := P) (B := Q) (Nat.le_add_right n (i : ℕ)) (Nat.add_lt_add_left i.isLt n)
    erw [h1, h2, ← GetDot.eq.Sum_MulGetS.une x P j, ← GetDot.eq.Sum_MulGetS.une y Q j]
    rfl
  ·
    symm
    apply @Tensor.GetAdd.eq.AddGetS.fin

@[path]
private lemma ndarray_vm
  [Mul α] [AddCommMonoid α]
-- given
  (x : NDArray α [n])
  (y : NDArray α [m])
  (P : NDArray α [n, k])
  (Q : NDArray α [m, k]) :
-- imply
  NDArray.vstack x y ⬝ᵥ NDArray.vstack P Q = id (α := NDArray α [k]) (x ⬝ᵥ P) + id (α := NDArray α [k]) (y ⬝ᵥ Q) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro j
  trans (id (α := NDArray α [k]) (x ⬝ᵥ P))[j] + (id (α := NDArray α [k]) (y ⬝ᵥ Q))[j]
  ·
    apply (GetDot.eq.Sum_MulGetS.ndarray_une _ _ j).trans
    rw [Fin.sum_univ_add]
    have h1 : (∑ i : Fin n, (NDArray.vstack x y)[Fin.castAdd m i] * id (α := NDArray α []) (NDArray.vstack P Q)[Fin.castAdd m i][j]) = ∑ i : Fin n, x[i] * id (α := NDArray α []) P[i][j] := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg₂ (fun a b : NDArray α [] => id (α := NDArray α []) a * b)
      ·
        simpa [GetElem.getElem, Fin.castAdd] using GetAppend.eq.Get.of.Lt.ndarray (A := x) (B := y) i.isLt
      ·
        apply congrArg (fun t : NDArray α [k] => (t[j] : NDArray α []))
        simpa [GetElem.getElem, Fin.castAdd] using GetAppend.eq.Get.of.Lt.ndarray (A := P) (B := Q) i.isLt
    have h2 : (∑ i : Fin m, (NDArray.vstack x y)[Fin.natAdd n i] * id (α := NDArray α []) (NDArray.vstack P Q)[Fin.natAdd n i][j]) = ∑ i : Fin m, y[i] * id (α := NDArray α []) Q[i][j] := by
      apply Finset.sum_congr rfl
      intro i _
      apply congrArg₂ (fun a b : NDArray α [] => id (α := NDArray α []) a * b)
      ·
        simpa [GetElem.getElem, Fin.natAdd, Nat.add_sub_cancel_left] using GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := x) (B := y) (Nat.le_add_right n (i : ℕ)) (Nat.add_lt_add_left i.isLt n)
      ·
        apply congrArg (fun t : NDArray α [k] => (t[j] : NDArray α []))
        simpa [GetElem.getElem, Fin.natAdd, Nat.add_sub_cancel_left] using GetAppend.eq.Get_Sub.of.GtAdd.Ge.ndarray (A := P) (B := Q) (Nat.le_add_right n (i : ℕ)) (Nat.add_lt_add_left i.isLt n)
    erw [h1, h2, ← GetDot.eq.Sum_MulGetS.ndarray_une x P j, ← GetDot.eq.Sum_MulGetS.ndarray_une y Q j]
    rfl
  ·
    symm
    apply GetAdd.eq.AddGetS.ndarray


-- created on 2026-08-23
-- updated on 2026-12-30
