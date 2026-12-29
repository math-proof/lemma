import Def.Data.Tensor.Defs.Part3
import Def.ListNat.ListNat.ListNat
import Def.Type.Type
import Def.Tensor.Tensor


@[path]
private lemma main
  {x : ℝ} :
-- imply
  min (0 : ℝ) x = -relu (-x) := by
-- proof
  unfold relu
  rw [min_comm, ← min_neg_neg]
  simp


-- created on 2021-12-25
-- updated on 2026-10-26
