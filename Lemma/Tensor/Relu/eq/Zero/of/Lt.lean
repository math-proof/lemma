import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Type.Type
import Def.Tensor.Tensor


@[path]
private lemma main
  {i l : ℤ}
-- given
  (h : i < l) :
-- imply
  relu (i + 1 - l) = 0 := by
-- proof
  unfold relu
  apply max_eq_right
  linarith [h]


-- created on 2022-04-01
