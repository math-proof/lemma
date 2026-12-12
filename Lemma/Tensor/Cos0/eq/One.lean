import Lemma.Tensor.DataCos.eq.CosData
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Lemma.Tensor.EqData1'1
import Lemma.Vector.Cos0.eq.One
open Tensor Vector


@[path]
private lemma main
  {s : List ℕ} :
-- imply
  (0 : Tensor ℝ s).cos = 1 := by
-- proof
  apply Eq.of.EqDataS
  rw [DataCos.eq.CosData, EqData0'0, EqData1'1, Vector.Cos0.eq.One]

@[path]
private lemma ndarray
  {s : List ℕ} :
-- imply
  (0 : NDArray ℝ s).cos = 1 := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact Real.cos_zero


-- created on 2026-09-03
-- updated on 2026-12-12
