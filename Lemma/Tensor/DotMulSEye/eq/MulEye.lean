import Lemma.Finset.MulSum.eq.Sum_Mul
import Lemma.Fin.Sum_MulDeltaS.eq.Delta
import Lemma.Tensor.GetDot.eq.Sum_MulGetS
import Lemma.Tensor.GetMulEye_Stack.eq.MulDelta
open Finset Nat Tensor Fin
set_option maxHeartbeats 400000


/--
attribute generated:
- [path](?lemma=Tensor.DotMulSEye.eq.MulEye)
- [comm](?lemma=Tensor.MulEye.eq.DotMulSEye)
-/
@[path, comm]
private lemma main
  [CommSemiring α] [CharZero α]
-- given
  (a b : Tensor α [d]) :
-- imply
  (Tensor.eye d * [_ < d] a) ⬝ᵥ (Tensor.eye d * [_ < d] b) = Tensor.eye d * [_ < d] (a * b) := by
-- proof
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.All_EqGetS.fin
  intro j
  have hL := Eq.trans rfl (GetDot.eq.Sum_MulGetS (Tensor.eye (α := α) d * [_ < d] a) (Tensor.eye (α := α) d * [_ < d] b) i j)
  simp only [id] at hL ⊢
  refine hL.trans ?_
  have hterm (k : Fin d) : id (α := Tensor α []) (Tensor.eye (α := α) d * [_ < d] a)[i][k] * id (α := Tensor α []) (Tensor.eye (α := α) d * [_ < d] b)[k][j] = Mul.mul (Mul.mul (↑((i = k : Bool).toNat) : Tensor α []) (id (α := Tensor α []) a[k])) (Mul.mul (↑((k = j : Bool).toNat) : Tensor α []) (id (α := Tensor α []) b[j])) := by
    have ha := (GetMulEye_Stack.eq.MulDelta a i k).trans ((↑((i = k : Bool).toNat) : Tensor α []).Mul (id (α := Tensor α []) a[k]))
    have hb := (GetMulEye_Stack.eq.MulDelta b k j).trans ((↑((k = j : Bool).toNat) : Tensor α []).Mul (id (α := Tensor α []) b[j]))
    simp only [id] at ha hb ⊢
    rw [ha, hb]
    exact Tensor.Mul (id (α := Tensor α []) _) (id (α := Tensor α []) _)
  have hsum : (∑ k : Fin d, id (α := Tensor α []) (Tensor.eye (α := α) d * [_ < d] a)[i][k] * id (α := Tensor α []) (Tensor.eye (α := α) d * [_ < d] b)[k][j]) = ∑ k : Fin d, Mul.mul (Mul.mul (↑((k = i : Bool).toNat) : Tensor α []) (id (α := Tensor α []) a[i])) (Mul.mul (↑((k = j : Bool).toNat) : Tensor α []) (id (α := Tensor α []) b[j])) := by
    apply Finset.sum_congr rfl
    intro k _
    refine (hterm k).trans ?_
    refine congrArg₂ Mul.mul ?_ rfl
    refine Eq.trans ?_ (congrArg (fun δ => Mul.mul δ (id (α := Tensor α []) a[i])) (by simp [ Fin.ext_iff, eq_comm] : (↑((i = k : Bool).toNat) : Tensor α []) = ↑((k = i : Bool).toNat)))
    if h : i = k then
      simp [h]
    else
      simp [h]
      erw [Nat.cast_zero]
      apply Eq.of.EqDataS
      have hmul : ∀ A B : Tensor α [], (Mul.mul A B).data = A.data * B.data := fun _ _ => rfl
      rw [hmul, hmul]
      have hz : (0 : Tensor α []).data = (0 : List.Vector α [].prod) := rfl
      rw [hz, zero_mul, zero_mul]
  refine hsum.trans ?_
  erw [sum_congr rfl fun u _ => mul_mul_mul_comm (↑((u = i : Bool).toNat) : Tensor α []) (id (α := Tensor α []) a[i]) (↑((u = j : Bool).toNat) : Tensor α []) (id (α := Tensor α []) b[j])]
  erw [Sum_Mul.eq.MulSum]
  erw [Sum_MulDeltaS.eq.Delta]
  have hR := (GetMulEye_Stack.eq.MulDelta (a * b) i j).trans ((↑((i = j : Bool).toNat) : Tensor α []).Mul (id (α := Tensor α []) (a * b)[j]))
  simp only [id] at hR
  refine Eq.trans ?_ hR.symm
  have hidx : Mul.mul (↑((i = j : Bool).toNat) : Tensor α []) (Mul.mul (id (α := Tensor α []) a[i]) (id (α := Tensor α []) b[j])) = Mul.mul (↑((i = j : Bool).toNat) : Tensor α []) (Mul.mul (id (α := Tensor α []) a[j]) (id (α := Tensor α []) b[j])) := by
    if h : i = j then
      simp [h]
    else
      simp [h]
      erw [Nat.cast_zero]
      apply Eq.of.EqDataS
      have hmul : ∀ A B : Tensor α [], (Mul.mul A B).data = A.data * B.data := fun _ _ => rfl
      have hz : (0 : Tensor α []).data = (0 : List.Vector α [].prod) := rfl
      rw [hmul, hmul, hz]
      change (0 : List.Vector α [].prod) * _ = (0 : List.Vector α [].prod) * _
      rw [zero_mul, zero_mul]
  refine hidx.trans ?_
  refine congrArg (fun x => Mul.mul (↑((i = j : Bool).toNat) : Tensor α []) x) ?_
  refine Eq.trans (b := id (α := Tensor α []) (Mul.mul a b)[j]) (Eq.symm ?_) ?_
  ·
    have h := GetMul.eq.MulGetS.fin (A := a) (B := b) (i := j)
    simp only [id]
    exact h
  ·
    simp only [id]
    rfl

@[path, comm]
private lemma ndarray
  [CommSemiring α] [CharZero α]
-- given
  (a b : NDArray α [d]) :
-- imply
  (NDArray.eye d * [_ : d] a) ⬝ᵥ (NDArray.eye d * [_ : d] b) = NDArray.eye d * [_ : d] (a * b) := by
-- proof
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  have hL := Eq.trans rfl (GetDot.eq.Sum_MulGetS.ndarray (NDArray.eye (α := α) d * [_ : d] a) (NDArray.eye (α := α) d * [_ : d] b) i j)
  simp only [id] at hL ⊢
  refine hL.trans ?_
  have hterm (k : Fin d) : id (α := NDArray α []) (NDArray.eye (α := α) d * [_ : d] a)[i][k] * id (α := NDArray α []) (NDArray.eye (α := α) d * [_ : d] b)[k][j] = Mul.mul (Mul.mul (↑((i = k : Bool).toNat) : NDArray α []) (id (α := NDArray α []) a[k])) (Mul.mul (↑((k = j : Bool).toNat) : NDArray α []) (id (α := NDArray α []) b[j])) := by
    have ha := (GetMulEye_Stack.eq.MulDelta.ndarray a i k).trans (Tensor.Mul.ndarray (↑((i = k : Bool).toNat) : NDArray α []) (id (α := NDArray α []) a[k]))
    have hb := (GetMulEye_Stack.eq.MulDelta.ndarray b k j).trans (Tensor.Mul.ndarray (↑((k = j : Bool).toNat) : NDArray α []) (id (α := NDArray α []) b[j]))
    simp only [id] at ha hb ⊢
    rw [ha, hb]
    exact Tensor.Mul.ndarray (id (α := NDArray α []) _) (id (α := NDArray α []) _)
  have hsum : (∑ k : Fin d, id (α := NDArray α []) (NDArray.eye (α := α) d * [_ : d] a)[i][k] * id (α := NDArray α []) (NDArray.eye (α := α) d * [_ : d] b)[k][j]) = ∑ k : Fin d, Mul.mul (Mul.mul (↑((k = i : Bool).toNat) : NDArray α []) (id (α := NDArray α []) a[i])) (Mul.mul (↑((k = j : Bool).toNat) : NDArray α []) (id (α := NDArray α []) b[j])) := by
    apply Finset.sum_congr rfl
    intro k _
    refine (hterm k).trans ?_
    refine congrArg₂ Mul.mul ?_ rfl
    refine Eq.trans ?_ (congrArg (fun δ => Mul.mul δ (id (α := NDArray α []) a[i])) (by simp [ Fin.ext_iff, eq_comm] : (↑((i = k : Bool).toNat) : NDArray α []) = ↑((k = i : Bool).toNat)))
    if h : i = k then
      simp [h]
    else
      simp [h]
      apply congrArg NDArray.mk
      funext t
      have h0 : (↑(0 : ℕ) : NDArray α []).data t = 0 := Nat.cast_zero
      rw [h0, zero_mul, zero_mul]
  refine hsum.trans ?_
  erw [sum_congr rfl fun u _ => mul_mul_mul_comm (↑((u = i : Bool).toNat) : NDArray α []) (id (α := NDArray α []) a[i]) (↑((u = j : Bool).toNat) : NDArray α []) (id (α := NDArray α []) b[j])]
  erw [Sum_Mul.eq.MulSum]
  have hdelta : (∑ u : Fin d, (↑((u = i : Bool).toNat) : NDArray α []) * ↑((u = j : Bool).toNat)) = ↑((i = j : Bool).toNat) := by
    apply congrArg NDArray.mk
    funext t
    change (∑ u : Fin d, (↑((u = i : Bool).toNat) : NDArray α []) * ↑((u = j : Bool).toNat)).data t =
      (↑((i = j : Bool).toNat) : NDArray α []).data t
    rw [DataSum.eq.Sum_Data.ndarray]
    rw [Finset.sum_apply]
    simp only [HMul.hMul]
    change (∑ u : Fin d, ((↑((u = i : Bool).toNat) : NDArray α []).data t * (↑((u = j : Bool).toNat) : NDArray α []).data t)) =
      (↑((i = j : Bool).toNat) : NDArray α []).data t
    simp [Nat.cast]
    exact Sum_MulDeltaS.eq.Delta (α := α) i j
  erw [hdelta]
  have hR := (GetMulEye_Stack.eq.MulDelta.ndarray (a * b) i j).trans (Tensor.Mul.ndarray (↑((i = j : Bool).toNat) : NDArray α []) (id (α := NDArray α []) (a * b)[j]))
  simp only [id] at hR
  refine Eq.trans ?_ hR.symm
  have hidx : Mul.mul (↑((i = j : Bool).toNat) : NDArray α []) (Mul.mul (id (α := NDArray α []) a[i]) (id (α := NDArray α []) b[j])) = Mul.mul (↑((i = j : Bool).toNat) : NDArray α []) (Mul.mul (id (α := NDArray α []) a[j]) (id (α := NDArray α []) b[j])) := by
    if h : i = j then
      simp [h]
    else
      simp [h]
      apply congrArg NDArray.mk
      funext t
      have h0 : (↑(0 : ℕ) : NDArray α []).data t = 0 := Nat.cast_zero
      rw [h0, zero_mul, zero_mul]
  refine hidx.trans ?_
  refine congrArg (fun x => Mul.mul (↑((i = j : Bool).toNat) : NDArray α []) x) ?_
  refine Eq.trans (b := id (α := NDArray α []) (Mul.mul a b)[j]) (Eq.symm ?_) ?_
  ·
    have h := GetMul.eq.MulGetS.ndarray (A := a) (B := b) (i := j)
    simp only [id]
    exact h
  ·
    simp only [id]
    rfl


-- created on 2026-09-02
-- updated on 2026-12-29
