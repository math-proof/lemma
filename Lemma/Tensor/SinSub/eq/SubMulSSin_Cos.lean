import Lemma.Tensor.DataCos.eq.CosData
import Lemma.Tensor.DataSin.eq.SinData
import Lemma.Tensor.DataSub.eq.SubDataS
import Lemma.Vector.SinSub.eq.SubMulSSin_Cos
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.SinSub.eq.SubMulSSin_Cos)
- [comm](?lemma=Tensor.SubMulSSin_Cos.eq.SinSub)
-/
@[path, comm]
private lemma main
-- given
  (X Y : Tensor ℝ s) :
-- imply
  (X - Y).sin = X.sin * Y.cos - Y.sin * X.cos := by
-- proof
  apply Eq.of.EqDataS
  simp [DataSin.eq.SinData]
  simp [DataSub.eq.SubDataS]
  simp [DataMul.eq.MulDataS]
  simp [SinSub.eq.SubMulSSin_Cos]
  simp [DataSin.eq.SinData, DataCos.eq.CosData]

@[path, comm]
private lemma ndarray
-- given
  (X Y : NDArray ℝ s) :
-- imply
  (X - Y).sin = X.sin * Y.cos - Y.sin * X.cos := by
-- proof
  apply congrArg NDArray.mk
  funext i
  exact Real.SinSub.eq.SubMulSSin_Cos (X.data i) (Y.data i)


-- created on 2026-09-02
-- updated on 2026-12-14
