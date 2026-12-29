import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Type.Type
import Def.Tensor.Tensor


@[path]
private lemma main
  {x : ℝ} :
-- imply
  max 0 x = relu x := by
-- proof
  unfold relu
  exact max_comm 0 x


-- created on 2021-12-19
