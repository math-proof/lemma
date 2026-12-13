import Lemma.Bool.SEq.of.SEq.SEq
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataAppend.as.AppendDataS
import Lemma.Tensor.Mul.eq.Mul_GetData_0
import Lemma.Vector.SEqMulS.of.SEq
open Bool Tensor Vector


private lemma mulAppendData
  [Mul α]
-- given
  (a : List.Vector α n)
  (b : List.Vector α m)
  (c : α) :
-- imply
  (a ++ b) * c = a * c ++ b * c := by
-- proof
  apply Subtype.ext
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  apply List.map_append

@[path]
private lemma scalar
  [Mul α]
-- given
  (A : Tensor α (n :: s))
  (B : Tensor α (m :: s))
  (c : α) :
-- imply
  Tensor.vstack A B * c = Tensor.vstack (A * c) (B * c) := by
-- proof
  apply Eq.of.EqDataS
  apply Eq.of.SEq
  apply SEq.of.SEq.SEq (c := (A.data ++ B.data) * c)
  ·
    rw [DataMul.eq.MulData]
    exact SEqMulS.of.SEq (DataAppend.as.AppendDataS A B) c
  ·
    rw [mulAppendData]
    rw [← DataMul.eq.MulData, ← DataMul.eq.MulData]
    exact DataAppend.as.AppendDataS (A * c) (B * c)

@[path]
private lemma ndarray_scalar
  [Mul α]
-- given
  (A : NDArray α (n :: s))
  (B : NDArray α (m :: s))
  (c : α) :
-- imply
  NDArray.vstack A B * c = NDArray.vstack (A * c) (B * c) := by
-- proof
  have hcast_mul {p q : ℕ} (h : p = q) (u : Fin p → α) :
    cast (congrArg (fun n => Fin n → α) h) u * c =
    cast (congrArg (fun n => Fin n → α) h) (u * c) := by
    subst h
    rfl
  have happ : (A.data ++ B.data) * c =
      A.data * c ++ B.data * c := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro k <;>
      simp only [HMul.hMul, HAppend.hAppend, Fin.append_left, Fin.append_right]
  have hlen : (n :: s).prod + (m :: s).prod = ((n + m) :: s).prod := by
    simp [List.prod_cons, Nat.right_distrib]
  apply congrArg NDArray.mk
  funext i
  exact congrFun
    ((hcast_mul hlen (A.data ++ B.data)).trans
      (congrArg (cast (congrArg (fun n => Fin n → α) hlen)) happ)) i

@[path]
private lemma main
  [Mul α]
-- given
  (A : Tensor α (n :: s))
  (B : Tensor α (m :: s))
  (C : Tensor α []) :
-- imply
  Tensor.vstack A B * C = Tensor.vstack (A * C) (B * C) := by
-- proof
  rw [Mul.eq.Mul_GetData_0]
  rw [Mul.eq.Mul_GetData_0 (X := A)]
  rw [Mul.eq.Mul_GetData_0 (X := B)]
  apply scalar

@[path]
private lemma ndarray
  [Mul α]
-- given
  (A : NDArray α (n :: s))
  (B : NDArray α (m :: s))
  (C : NDArray α []) :
-- imply
  NDArray.vstack A B * C = NDArray.vstack (A * C) (B * C) := by
-- proof
  rw [Mul.eq.Mul_GetData_0.ndarray]
  rw [Mul.eq.Mul_GetData_0.ndarray (X := A)]
  rw [Mul.eq.Mul_GetData_0.ndarray (X := B)]
  apply ndarray_scalar


-- created on 2021-12-30
-- updated on 2026-12-13
