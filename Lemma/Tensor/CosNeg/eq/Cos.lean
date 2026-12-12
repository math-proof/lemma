import Lemma.Tensor.DataCos.eq.CosData
import Lemma.Vector.CosNeg.eq.Cos
import Lemma.Tensor.DataNeg.eq.NegData
import Lemma.Tensor.Eq.is.EqDataS
open Tensor Vector


@[path]
private lemma main
-- given
  (X : Tensor ℝ s) :
-- imply
  (-X).cos = X.cos := by
-- proof
  apply Eq.of.EqDataS
  simp [DataCos.eq.CosData, DataNeg.eq.NegData]
  exact CosNeg.eq.Cos X.data

@[path]
private lemma ndarray
-- given
  (X : NDArray ℝ s) :
-- imply
  (-X).cos = X.cos := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact Real.cos_neg (X.data i)


-- created on 2026-09-03
-- updated on 2026-12-12
