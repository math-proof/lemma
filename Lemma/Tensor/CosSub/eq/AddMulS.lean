import Lemma.Tensor.DataCos.eq.CosData
import Lemma.Tensor.DataSin.eq.SinData
import Lemma.Tensor.DataSub.eq.SubDataS
import Lemma.Vector.CosSub.eq.AddMulS
import Theorem.Data.Tensor.Functions
open Tensor Vector


/--
attribute generated:
- [path](?lemma=Tensor.CosSub.eq.AddMulS)
- [comm](?lemma=Tensor.CosSub.eq.AddMulS)
-/
@[path, comm]
private lemma main
-- given
  (X Y : Tensor ℝ s) :
-- imply
  (X - Y).cos = X.cos * Y.cos + X.sin * Y.sin := by
-- proof
  apply Eq.of.EqDataS
  simp [DataCos.eq.CosData]
  simp [DataSub.eq.SubDataS]
  simp [DataAdd.eq.AddDataS]
  simp [DataMul.eq.MulDataS]
  simp [CosSub.eq.AddMulS]
  simp [DataCos.eq.CosData, DataSin.eq.SinData]


-- created on 2026-09-02
