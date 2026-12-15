import Lemma.Bool.SEq.is.Eq
import Lemma.Tensor.DataUnsqueeze.as.Data
import Lemma.Tensor.Eq.is.EqDataS
open Bool Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α s) :
-- imply
  (X.unsqueeze 0).unsqueeze 1 = (X.unsqueeze 0).unsqueeze 0 := by
-- proof
  apply Eq.of.EqDataS
  apply Eq.of.SEq
  exact (DataUnsqueeze.as.Data (X := X.unsqueeze 0) (d := 1)).trans (DataUnsqueeze.as.Data (X := X.unsqueeze 0) (d := 0)).symm

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α s) :
-- imply
  (X.unsqueeze 0).unsqueeze 1 = (X.unsqueeze 0).unsqueeze 0 := by
-- proof
  apply congrArg NDArray.mk
  funext i
  simp only [NDArray.unsqueeze, NDArray.reshape]
  split <;> try split
  all_goals try rfl


-- created on 2026-07-30
-- updated on 2026-12-15
