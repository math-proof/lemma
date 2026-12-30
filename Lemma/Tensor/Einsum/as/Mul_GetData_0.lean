import Lemma.Bool.SEq.is.EqCast.of.Eq
import Lemma.Bool.Cast.of.SEq.Eq
import Lemma.Bool.SEq.is.Eq
import Lemma.Tensor.DataMul.eq.MulData
import Lemma.Tensor.DataMul.eq.Mul_Data
import Lemma.Vector.Eq.is.All_EqGetS
import Lemma.Vector.GetMul.eq.MulGet
import Lemma.Vector.GetMul.eq.Mul_Get
import Def.Tensor.Tensor_MatmulShape.Tensor
open List Tensor Vector Bool Fin


/--
attribute generated:
- [path](?lemma=Tensor.Einsum.as.Mul_GetData_0)
- [cast](?lemma=Tensor.Einsum.eq.Cast_Mul_GetData_0)
-/
@[path, cast]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α s)
  (Y : Tensor α []) :
-- imply
  X.einsum Y ≃ X * Y.data[0] := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  .
    unfold einsum
    simp
    split_ifs with h_s
    ·
      apply Cast.of.SEq.Eq
      .
        simp [List.matmul_shape]
      .
        subst h_s
        apply SEq.of.Eq
        apply Eq.of.EqDataS
        rw [DataMul.eq.MulData]
        rw [DataMul.eq.Mul_Data]
        apply Eq.of.All_EqGetS
        intro i
        fin_cases i
        rw [GetMul.eq.MulGet]
        rw [GetMul.eq.Mul_Get]
        rfl
    ·
      simp
  .
    simp [List.matmul_shape]

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α s)
  (Y : NDArray α []) :
-- imply
  Function.SEq (X.einsum Y).data (X * Y.data ⟨0, by simp⟩).data := by
-- proof
  cases s with
  | nil =>
    refine ⟨rfl, ?_⟩
    apply heq_of_eq
    funext i
    fin_cases i
    rfl
  | cons n s =>
    refine ⟨rfl, ?_⟩
    apply heq_of_eq
    funext i
    rfl


-- created on 2026-01-06
-- updated on 2026-12-14
