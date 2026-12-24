import Lemma.Tensor.HeadDataSum.eq.SumData
import Lemma.Tensor.SEqResize_0.of.Eq_Get_0.GtLength_0
import Lemma.Tensor.SEqMulS.of.SEq.SEq
import Lemma.Tensor.SEqSumS.of.SEq
import Lemma.Vector.SEqMulS.of.SEq.SEq
import Instance.LinearAlgebra.Matrix.Matmul
open Bool Tensor Vector


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (A B : Tensor α [n]) :
-- imply
  A ⬝ᵥ B = (A * B).sum 0 := by
-- proof
  simp [Dot.dot]
  unfold einsum
  simp
  apply Eq.of.EqDataS
  simp
  apply @Vector.Eq.of.All_EqGetS.fin
  intro i
  fin_cases i
  repeat erw [Vector.Get_0.eq.Head.fin]
  simp [HeadDataSum.eq.SumData]
  erw [DataMul.eq.MulDataS]
  congr 1
  ·
    simp
  ·
    apply HEq.SEq
    apply Vector.SEqMulS.of.SEq.SEq <;>
    ·
      apply SEqDataS.of.SEq
      apply SEqResize_0.of.Eq_Get_0.GtLength_0
      ·
        simp
      ·
        simp

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (A B : NDArray α [n]) :
-- imply
  A ⬝ᵥ B = (A * B).sum 0 := by
-- proof
  simp [Dot.dot]
  exact eq_of_heq (SEqSumS.of.SEq.ndarray
    (SEq.of.SEqDataS.Eq.ndarray (by simp)
      (SEqMulS.of.SEq.SEq.ndarray
        (SEqDataS.of.SEq.ndarray (SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray
          (s := [n]) (n := n ⊔ n) (by simp) (by simp) A))
        (SEqDataS.of.SEq.ndarray (SEqResize_0.of.Eq_Get_0.GtLength_0.ndarray
          (s := [n]) (n := n ⊔ n) (by simp) (by simp) B)))) 0).2


-- created on 2026-07-11
-- updated on 2026-12-24
