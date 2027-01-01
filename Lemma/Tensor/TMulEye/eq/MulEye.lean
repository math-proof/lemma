import Lemma.Tensor.GetMulEye_Stack.eq.MulDelta
import Lemma.Tensor.EqGetT
import Def.Tensor.Tensor.Nat
open Nat Tensor
set_option maxHeartbeats 500000


/--
attribute generated:
- [path](?lemma=Tensor.TMulEye.eq.MulEye)
- [comm](?lemma=Tensor.MulEye.eq.TMulEye)
-/
@[path, comm]
private lemma main
  [Semiring α] [CharZero α]
-- given
  (x : Tensor α [d]) :
-- imply
  ((Tensor.eye d : Tensor α [d, d]) * [_ < d] x)ᵀ = (Tensor.eye d : Tensor α [d, d]) * [_ < d] x := by
-- proof
  let I : Tensor α [d, d] := Tensor.eye d
  let M : Tensor α [d, d] := I * [_ < d] x
  change Mᵀ = M
  apply Eq.of.All_EqGetS.fin
  intro i
  apply Eq.of.All_EqGetS.fin
  intro j
  conv_lhs => erw [EqGetT.fin]
  have hL := (GetMulEye_Stack.eq.MulDelta x j i).trans ((↑((j = i : Bool).toNat) : Tensor α []).Mul (id (α := Tensor α []) x[i]))
  have hR := (GetMulEye_Stack.eq.MulDelta x i j).trans ((↑((i = j : Bool).toNat) : Tensor α []).Mul (id (α := Tensor α []) x[j]))
  simp only [id, M, I] at hL hR ⊢
  refine hL.trans (Eq.trans ?_ hR.symm)
  have hδ : (↑((j = i : Bool).toNat) : Tensor α []) = (↑((i = j : Bool).toNat) : Tensor α []) := by
    simp [ Fin.ext_iff, eq_comm]
  rw [hδ]
  if hij : i = j then
    simp [hij]
  else
    simp [hij]
    erw [Nat.cast_zero]
    apply Eq.of.EqDataS
    have hmul : ∀ A B : Tensor α [], (Mul.mul A B).data = A.data * B.data := fun _ _ => rfl
    rw [hmul, hmul]
    have hz : (0 : Tensor α []).data = (0 : List.Vector α [].prod) := rfl
    rw [hz]
    rw [zero_mul, zero_mul]

@[path, comm]
private lemma ndarray
  [Semiring α] [CharZero α]
-- given
  (x : NDArray α [d]) :
-- imply
  ((NDArray.eye d : NDArray α [d, d]) * [_ : d] x).T = (NDArray.eye d : NDArray α [d, d]) * [_ : d] x := by
-- proof
  let I : NDArray α [d, d] := NDArray.eye d
  let M : NDArray α [d, d] := I * [_ : d] x
  let Mt : NDArray α [d, d] := M.T
  change Mt = M
  apply Eq.of.All_EqGetS.ndarray
  intro i
  apply Eq.of.All_EqGetS.ndarray
  intro j
  conv_lhs => erw [EqGetT.ndarray]
  have hL := (GetMulEye_Stack.eq.MulDelta.ndarray x j i).trans (Tensor.Mul.ndarray (↑((j = i : Bool).toNat) : NDArray α []) (id (α := NDArray α []) x[i]))
  have hR := (GetMulEye_Stack.eq.MulDelta.ndarray x i j).trans (Tensor.Mul.ndarray (↑((i = j : Bool).toNat) : NDArray α []) (id (α := NDArray α []) x[j]))
  simp only [id, M, I] at hL hR ⊢
  refine hL.trans (Eq.trans ?_ hR.symm)
  have hδ : (↑((j = i : Bool).toNat) : NDArray α []) = (↑((i = j : Bool).toNat) : NDArray α []) := by
    simp [ Fin.ext_iff, eq_comm]
  rw [hδ]
  if hij : i = j then
    simp [hij]
  else
    simp [hij]
    apply congrArg NDArray.mk
    funext k
    have h0 : (0 : NDArray α []).data k = 0 := rfl
    rw [h0, zero_mul, zero_mul]


-- created on 2026-09-02
-- updated on 2026-12-29
