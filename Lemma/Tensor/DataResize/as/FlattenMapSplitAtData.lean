import Lemma.Bool.SEq.is.EqCast.of.Eq
import Instance.Data.Tensor.Tensor
open List Bool Fin


/--
attribute generated:
- [path](?lemma=Tensor.DataResize.as.FlattenMapSplitAtData)
- [cast](?lemma=Tensor.DataResize.eq.Cast_FlattenMapSplitAtData)
-/
@[path, cast]
private lemma main
  [Zero α]
  {s : List ℕ}
-- given
  (X : Tensor α s)
  (d : Fin s.length)
  (n : ℕ) :
-- imply
  (X.resize d n).data ≃ ((X.data.splitAt d).map (·.resize (n * (s.drop d.succ).prod))).flatten := by
-- proof
  apply SEq.of.Eq_Cast.Eq
  simp [Tensor.resize]
  simp [ProdSet.eq.MulProd_Mul_Prod.of.GtLength d.isLt]


-- created on 2026-07-13
-- updated on 2026-12-14
