import Lemma.Nat.EqMod_1'0
import Lemma.Tensor.Stack.of.All_Eq
import Lemma.Tensor.EqStack_Get
import Lemma.Tensor.GetCast.as.Get.of.Eq.GtLength_0
import Lemma.Tensor.GetRepeat_0.as.Get_Mod_Get.of.GtMul_Get.GtLength_0
import Lemma.Tensor.Mul_Stack.eq.Stack_Mul
import Lemma.Tensor.Mul_SumStack.eq.SumStack_Mul
import Def.FunctionFin_Tensor.Tensor_Cons
open Fin Nat Tensor Bool


/--
attribute generated:
- [path](?lemma=Tensor.Mul_Sum_0.eq.Sum_MulCast_RepeatUnsqueeze)
- [comm](?lemma=Tensor.Sum_MulCast_RepeatUnsqueeze.eq.Mul_Sum_0)
-/
@[path, comm]
private lemma main
  [NonUnitalNonAssocSemiring α]
-- given
  (X : Tensor α (n :: s))
  (A : Tensor α s) :
-- imply
  let S : Tensor α s := X.sum 0
  A * S = (cast (congrArg (Tensor α) (by simp)) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n) * X).sum 0 := by
-- proof
  simp
  have h_X := EqStack_Get.fin X
  rw [← h_X]
  have h_s : (s.insertIdx 0 1).set 0 (n * (s.insertIdx 0 1)[0]) = n :: s := by
    simp
  have h_mul_stack := Mul_Stack.eq.Stack_Mul.fin (cast (congrArg (Tensor α) h_s) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n)) (fun i => X[i])
  simp [GetElem.getElem] at h_mul_stack
  have h_all : ∀ i : Fin n, (cast (congrArg (Tensor α) h_s) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n)).get i = A := by
    intro i
    erw [GetCast.eq.Cast_Get.of.Eq.GtLength_0.fin (s' := n :: s) (i := ⟨i, by grind⟩) (by grind) (by grind)]
    simp
    apply EqCast.of.SEq
    erw [GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.fin (by grind) (by grind)]
    simp [EqMod_1'0]
    erw [EqGetUnsqueeze_0.fin]
    aesop
  have h_all_id : ∀ i : Fin n, id (α := Tensor α s) ((cast (congrArg (Tensor α) h_s) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n)).get i) = A := by
    intro i
    rw [h_all i]
    rfl
  have h_stack : [i<n]id (α := Tensor α s) ((cast (congrArg (Tensor α) h_s) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n)).get i) * id (α := Tensor α s) X[i] =
      [i<n]A * id (α := Tensor α s) X[i] := by
    apply Stack.of.All_Eq.fin (s := s)
    intro i
    rw [h_all_id i]
  erw [h_stack] at h_mul_stack
  conv_rhs =>
    arg 1
    erw [h_mul_stack]
  apply Mul_SumStack.eq.SumStack_Mul
@[path, comm]
private lemma ndarray
  [NonUnitalNonAssocSemiring α]
-- given
  (X : NDArray α (n :: s))
  (A : NDArray α s) :
-- imply
  let S : NDArray α s := X.sum 0
  A * S = (cast (congrArg (NDArray α) (by simp)) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n) * X).sum 0 := by
-- proof
  simp
  have h_X := EqStack_Get.ndarray X
  rw [← h_X]
  have h_s : (s.insertIdx 0 1).set 0 (n * (s.insertIdx 0 1)[0]) = n :: s := by
    simp
  have h_mul_stack := Mul_Stack.eq.Stack_Mul.ndarray_fin (cast (congrArg (NDArray α) h_s) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n)) (fun i => X[i])
  simp [GetElem.getElem] at h_mul_stack
  have h_all : ∀ i : Fin n, (cast (congrArg (NDArray α) h_s) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n)).get i = A := by
    intro i
    have hcast := GetCast.eq.Cast_Get.of.Eq.GtLength_0.ndarray (h₀ := by simp) h_s ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n) (⟨i.val, by simp⟩)
    simp only [GetElem.getElem] at hcast
    erw [hcast]
    simp
    apply EqCast.of.SEq
    have hrep := GetRepeat_0.eq.Cast_Get_Mod_Get.of.GtMul_Get.GtLength_0.ndarray
      (s := s.insertIdx 0 1) (n := n) (i := i.val) (X := A.unsqueeze 0)
      (by simp) (by simp)
    simp only [GetElem.getElem] at hrep
    erw [hrep]
    simp [EqMod_1'0]
    apply SEqCast.of.SEq.Eq (by simp)
    exact Bool.SEq.of.Eq (EqGetUnsqueeze_0.ndarray A)
  have h_all_id : ∀ i : Fin n, id (α := NDArray α s) ((cast (congrArg (NDArray α) h_s) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n)).get i) = A := by
    intro i
    rw [h_all i]
    rfl
  have h_stack : [i : n] id (α := NDArray α s) ((cast (congrArg (NDArray α) h_s) ((A.unsqueeze 0).repeat ⟨0, by grind⟩ n)).get i) * id (α := NDArray α s) X[i] =
      [i : n] A * id (α := NDArray α s) X[i] := by
    apply Stack.of.All_Eq.ndarray_fin (s := s)
    intro i
    rw [h_all_id i]
  erw [h_stack] at h_mul_stack
  conv_rhs =>
    arg 1
    erw [h_mul_stack]
  apply Mul_SumStack.eq.SumStack_Mul.ndarray


-- created on 2026-07-22
-- updated on 2026-12-25
