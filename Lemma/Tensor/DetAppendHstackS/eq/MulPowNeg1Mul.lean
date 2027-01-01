import Lemma.Tensor.Det.of.Eq
import Lemma.Tensor.DetAppendHstackS.eq.MulDetS
import Lemma.Tensor.DetDot.eq.MulPowNeg1Mul
import Lemma.Tensor.DotAppendSHstackS.eq.AppendHstackSAddSDotS
import Lemma.Tensor.EqDot0_0
import Lemma.Tensor.EqDot_0'0
import Lemma.Tensor.EqDot_Eye
import Lemma.Tensor.EqMul1
import Lemma.Tensor.MulMul.eq.Mul_Mul
import Def.Tensor.Tensor.Nat
open Tensor


private lemma det_cast_add_comm
  [CommRing α]
  {m n : ℕ}
-- given
  (X : Tensor α [m + n, n + m]) :
-- imply
  id (α := Tensor α []) X.det = id (α := Tensor α []) (cast (congrArg (fun t => Tensor α [t, n + m]) (Nat.add_comm m n)) X : Tensor α [n + m, n + m]).det := by
-- proof
  unfold Tensor.det
  rw [dite_eq_right (by simp : ¬[m + n, n + m].length > 2), dite_eq_right (by simp : ¬[m + n, n + m].length < 2)]
  rw [dite_eq_right (by simp : ¬[n + m, n + m].length > 2), dite_eq_right (by simp : ¬[n + m, n + m].length < 2)]
  simp [Nat.add_comm m n]

private lemma ndarray_det_cast_add_comm
  [CommRing α]
  {m n : ℕ}
-- given
  (X : NDArray α [m + n, n + m]) :
-- imply
  id (α := NDArray α []) X.det = id (α := NDArray α []) (cast (congrArg (fun t => NDArray α [t, n + m]) (Nat.add_comm m n)) X : NDArray α [n + m, n + m]).det := by
-- proof
  unfold NDArray.det
  rw [dite_eq_right (by simp : ¬[m + n, n + m].length > 2), dite_eq_right (by simp : ¬[m + n, n + m].length < 2)]
  rw [dite_eq_right (by simp : ¬[n + m, n + m].length > 2), dite_eq_right (by simp : ¬[n + m, n + m].length < 2)]
  simp [Nat.add_comm m n]

@[path]
private lemma main
  [CommRing α] [CharZero α]
  {m n : ℕ}
-- given
  (A : Tensor α [m, m])
  (B : Tensor α [n, n])
  (C : Tensor α [m, n]) :
-- imply
  (Tensor.vstack (C.hstack A) (B.hstack (0 : Tensor α [n, m]))).det =
    (-1) ^ (m * n) * id (α := Tensor α []) A.det * id (α := Tensor α []) B.det := by
-- proof
  let X := Tensor.vstack (C.hstack A) (B.hstack (0 : Tensor α [n, m]))
  let P := Tensor.vstack ((0 : Tensor α [n, m]).hstack (Tensor.eye n)) ((Tensor.eye m).hstack (0 : Tensor α [m, n]))
  let T := Tensor.vstack (A.hstack C) ((0 : Tensor α [n, m]).hstack B)
  have hC0 : id (α := Tensor α [m, m]) (C ⬝ᵥ (0 : Tensor α [n, m])) = 0 := EqDot_0'0 C
  have hAI : id (α := Tensor α [m, m]) (A ⬝ᵥ Tensor.eye (α := α) m) = A := by
    simp [id, EqDot_Eye]
  have hCI : id (α := Tensor α [m, n]) (C ⬝ᵥ Tensor.eye (α := α) n) = C := by
    simp [id, EqDot_Eye]
  have hA0 : id (α := Tensor α [m, n]) (A ⬝ᵥ (0 : Tensor α [m, n])) = 0 := EqDot_0'0 A
  have hB0 : id (α := Tensor α [n, m]) (B ⬝ᵥ (0 : Tensor α [n, m])) = 0 := EqDot_0'0 B
  have h0I : id (α := Tensor α [n, m]) ((0 : Tensor α [n, m]) ⬝ᵥ Tensor.eye (α := α) m) = 0 := by
    simp [id, EqDot0_0]
  have hBI : id (α := Tensor α [n, n]) (B ⬝ᵥ Tensor.eye (α := α) n) = B := by
    simp [id, EqDot_Eye]
  have h00 : id (α := Tensor α [n, n]) ((0 : Tensor α [n, m]) ⬝ᵥ (0 : Tensor α [m, n])) = 0 := by
    simp [id, EqDot0_0]
  have hprod : X ⬝ᵥ P = T := by
    simp [X, P, T]
    rw [DotAppendSHstackS.eq.AppendHstackSAddSDotS, hC0, hAI, hCI, hA0, hB0, h0I, hBI, h00]
    simp [zero_add, add_zero]
    rfl
  have hT := DetAppendHstackS.eq.MulDetS.triu A B C
  have hs : [m + n, n + m] = [n + m, n + m] := by simp [Nat.add_comm]
  let Xsq : Tensor α [n + m, n + m] :=
    cast (congrArg (fun t => Tensor α [t, n + m]) (Nat.add_comm m n)) X
  have hX : Xsq ≃ X := by convert Bool.SEqCast.of.Eq (Vector := Tensor α) hs X
  have hXP : Xsq ⬝ᵥ P ≃ X ⬝ᵥ P := SEqDotS.of.SEq hX P
  have hXPT : Xsq ⬝ᵥ P ≃ T := hXP.trans (Bool.SEq.of.Eq hprod)
  have hdot := DetDot.eq.MulPowNeg1Mul (m := n) (n := m) Xsq
  have hXdet := (det_cast_add_comm (m := m) (n := n) X).symm
  have hXPdet : id (α := Tensor α []) (Xsq ⬝ᵥ P).det = id (α := Tensor α []) T.det := by
    apply Eq.trans (det_cast_add_comm (m := n) (n := m) (Xsq ⬝ᵥ P))
    apply congrArg (id (α := Tensor α []))
    apply Det.of.Eq
    apply Eq.trans _ (SEq.cast hXPT)
    apply eq_of_heq
    apply HEq.trans (cast_heq _ _)
    exact (cast_heq _ _).symm
  have hneg : (-1 : Tensor α []) ^ (2 * (m * n)) = 1 :=
    Even.neg_one_pow (even_two_mul (m * n))
  have hdot' : id (α := Tensor α []) (Xsq ⬝ᵥ P).det =
      (-1 : Tensor α []) ^ (m * n) * id (α := Tensor α []) X.det := by
    simp only [id] at hdot hXdet ⊢
    rw [hdot, Nat.mul_comm n m, hXdet]
    rfl
  have hsign : id (α := Tensor α []) X.det =
      (-1 : Tensor α []) ^ (m * n) * id (α := Tensor α []) T.det := calc
    _ = (1 : Tensor α []) * id (α := Tensor α []) X.det :=
      (Tensor.EqMul1 (id (α := Tensor α []) X.det)).symm
    _ = (-1 : Tensor α []) ^ (2 * (m * n)) * id (α := Tensor α []) X.det := by
      rw [hneg]
    _ = (-1 : Tensor α []) ^ (m * n + m * n) * id (α := Tensor α []) X.det := by
      rw [two_mul]
    _ = (-1 : Tensor α []) ^ (m * n) * (-1 : Tensor α []) ^ (m * n) * id (α := Tensor α []) X.det := by
      let a := (-1 : Tensor α []) ^ (m * n)
      exact congrArg (fun t : Tensor α [] => t * id (α := Tensor α []) X.det)
        ((pow_add (-1 : Tensor α []) (m * n) (m * n)).trans (Tensor.Mul a a).symm)
    _ = (-1 : Tensor α []) ^ (m * n) * ((-1 : Tensor α []) ^ (m * n) * id (α := Tensor α []) X.det) :=
      MulMul.eq.Mul_Mul _ _ _
    _ = (-1 : Tensor α []) ^ (m * n) * id (α := Tensor α []) (Xsq ⬝ᵥ P).det := by
      rw [← hdot']
    _ = (-1 : Tensor α []) ^ (m * n) * id (α := Tensor α []) T.det := by
      rw [hXPdet]
  show id (α := Tensor α []) X.det = (-1) ^ (m * n) * id (α := Tensor α []) A.det * id (α := Tensor α []) B.det
  rw [hsign, hT]
  apply (MulMul.eq.Mul_Mul _ _ _).symm

@[path]
private lemma ndarray
  [CommRing α] [CharZero α]
  {m n : ℕ}
-- given
  (A : NDArray α [m, m])
  (B : NDArray α [n, n])
  (C : NDArray α [m, n]) :
-- imply
  (NDArray.vstack (C.hstack A) (B.hstack (0 : NDArray α [n, m]))).det =
    (-1) ^ (m * n) * id (α := NDArray α []) A.det * id (α := NDArray α []) B.det := by
-- proof
  let X := NDArray.vstack (C.hstack A) (B.hstack (0 : NDArray α [n, m]))
  let P := NDArray.vstack ((0 : NDArray α [n, m]).hstack (NDArray.eye n)) ((NDArray.eye m).hstack (0 : NDArray α [m, n]))
  let T := NDArray.vstack (A.hstack C) ((0 : NDArray α [n, m]).hstack B)
  have hC0 : id (α := NDArray α [m, m]) (C ⬝ᵥ (0 : NDArray α [n, m])) = 0 := EqDot_0'0.ndarray C
  have hAI : id (α := NDArray α [m, m]) (A ⬝ᵥ NDArray.eye (α := α) m) = A := by
    simp [id, EqDot_Eye.ndarray]
  have hCI : id (α := NDArray α [m, n]) (C ⬝ᵥ NDArray.eye (α := α) n) = C := by
    simp [id, EqDot_Eye.ndarray]
  have hA0 : id (α := NDArray α [m, n]) (A ⬝ᵥ (0 : NDArray α [m, n])) = 0 := EqDot_0'0.ndarray A
  have hB0 : id (α := NDArray α [n, m]) (B ⬝ᵥ (0 : NDArray α [n, m])) = 0 := EqDot_0'0.ndarray B
  have h0I : id (α := NDArray α [n, m]) ((0 : NDArray α [n, m]) ⬝ᵥ NDArray.eye (α := α) m) = 0 := by
    simp [id, EqDot0_0.ndarray]
  have hBI : id (α := NDArray α [n, n]) (B ⬝ᵥ NDArray.eye (α := α) n) = B := by
    simp [id, EqDot_Eye.ndarray]
  have h00 : id (α := NDArray α [n, n]) ((0 : NDArray α [n, m]) ⬝ᵥ (0 : NDArray α [m, n])) = 0 := by
    simp [id, EqDot0_0.ndarray]
  have hprod : X ⬝ᵥ P = T := by
    simp [X, P, T]
    rw [DotAppendSHstackS.eq.AppendHstackSAddSDotS.ndarray, hC0, hAI, hCI, hA0, hB0, h0I, hBI, h00]
    simp [zero_add, add_zero]
    rfl
  have hT := DetAppendHstackS.eq.MulDetS.ndarray_triu A B C
  have hs : [m + n, n + m] = [n + m, n + m] := by simp [Nat.add_comm]
  let Xsq : NDArray α [n + m, n + m] :=
    cast (congrArg (fun t => NDArray α [t, n + m]) (Nat.add_comm m n)) X
  have hX : Xsq ＝ X := by convert Bool.SEqCast.of.Eq (Vector := NDArray α) hs X
  have hXP : Xsq ⬝ᵥ P ＝ X ⬝ᵥ P := SEqDotS.of.SEq.ndarray hX P
  have hXPT : Xsq ⬝ᵥ P ＝ T := hXP.trans (Bool.SEq.of.Eq hprod)
  have hdot := DetDot.eq.MulPowNeg1Mul.ndarray (m := n) (n := m) Xsq
  have hXdet := (ndarray_det_cast_add_comm (m := m) (n := n) X).symm
  have hXPdet : id (α := NDArray α []) (Xsq ⬝ᵥ P).det = id (α := NDArray α []) T.det := by
    apply Eq.trans (ndarray_det_cast_add_comm (m := n) (n := m) (Xsq ⬝ᵥ P))
    apply congrArg (id (α := NDArray α []))
    apply Det.of.Eq.ndarray
    apply Eq.trans _ (SEq.cast hXPT)
    apply eq_of_heq
    apply HEq.trans (cast_heq _ _)
    exact (cast_heq _ _).symm
  have hneg : (-1 : NDArray α []) ^ (2 * (m * n)) = 1 :=
    Even.neg_one_pow (even_two_mul (m * n))
  have hdot' : id (α := NDArray α []) (Xsq ⬝ᵥ P).det =
      (-1 : NDArray α []) ^ (m * n) * id (α := NDArray α []) X.det := by
    simp only [id] at hdot hXdet ⊢
    rw [hdot, Nat.mul_comm n m, hXdet]
    rfl
  have hsign : id (α := NDArray α []) X.det =
      (-1 : NDArray α []) ^ (m * n) * id (α := NDArray α []) T.det := calc
    _ = (1 : NDArray α []) * id (α := NDArray α []) X.det :=
      (Tensor.EqMul1.ndarray (id (α := NDArray α []) X.det)).symm
    _ = (-1 : NDArray α []) ^ (2 * (m * n)) * id (α := NDArray α []) X.det := by
      rw [hneg]
    _ = (-1 : NDArray α []) ^ (m * n + m * n) * id (α := NDArray α []) X.det := by
      rw [two_mul]
    _ = (-1 : NDArray α []) ^ (m * n) * (-1 : NDArray α []) ^ (m * n) * id (α := NDArray α []) X.det := by
      exact congrArg (fun t : NDArray α [] => t * id (α := NDArray α []) X.det)
        (pow_add (-1 : NDArray α []) (m * n) (m * n))
    _ = (-1 : NDArray α []) ^ (m * n) * ((-1 : NDArray α []) ^ (m * n) * id (α := NDArray α []) X.det) :=
      MulMul.eq.Mul_Mul.ndarray _ _ _
    _ = (-1 : NDArray α []) ^ (m * n) * id (α := NDArray α []) (Xsq ⬝ᵥ P).det := by
      rw [← hdot']
    _ = (-1 : NDArray α []) ^ (m * n) * id (α := NDArray α []) T.det := by
      rw [hXPdet]
  show id (α := NDArray α []) X.det = (-1) ^ (m * n) * id (α := NDArray α []) A.det * id (α := NDArray α []) B.det
  rw [hsign, hT]
  apply (MulMul.eq.Mul_Mul.ndarray _ _ _).symm


-- created on 2020-08-19
-- updated on 2026-12-31
