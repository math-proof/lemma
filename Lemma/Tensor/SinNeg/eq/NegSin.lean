import Lemma.Tensor.DataSin.eq.SinData
import Lemma.Vector.SinNeg.eq.NegSin
import Lemma.Tensor.DataNeg.eq.NegData
import Lemma.Tensor.Eq.is.EqDataS
open Tensor Vector


@[path]
private lemma main
-- given
  (X : Tensor ℝ s) :
-- imply
  (-X).sin = -X.sin := by
-- proof
  apply Eq.of.EqDataS
  simp [DataSin.eq.SinData, DataNeg.eq.NegData]
  exact SinNeg.eq.NegSin X.data

@[path]
private lemma ndarray
-- given
  (X : NDArray ℝ s) :
-- imply
  (-X).sin = -X.sin := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact Real.SinNeg.eq.NegSin (X.data i)


-- created on 2026-09-03
-- updated on 2026-12-14
