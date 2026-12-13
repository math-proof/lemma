import Lemma.Tensor.DataSin.eq.SinData
import Lemma.Tensor.Eq.is.EqDataS
import Lemma.Tensor.EqData0'0
import Lemma.Vector.Sin0.eq.Zero
open Tensor Vector


@[path]
private lemma main
  {s : List ℕ} :
-- imply
  (0 : Tensor ℝ s).sin = 0 := by
-- proof
  apply Eq.of.EqDataS
  rwa [DataSin.eq.SinData, EqData0'0, Vector.Sin0.eq.Zero]

@[path]
private lemma ndarray
  {s : List ℕ} :
-- imply
  (0 : NDArray ℝ s).sin = 0 := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact Real.Sin0.eq.Zero


-- created on 2026-09-03
-- updated on 2026-12-14
