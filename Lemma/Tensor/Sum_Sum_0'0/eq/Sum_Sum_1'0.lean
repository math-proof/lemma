import Lemma.Tensor.Sum_Sum_0'0.as.Sum_Sum_1'0
open Bool Tensor


/--
attribute generated:
- [path](?lemma=Tensor.Sum_Sum_0'0.eq.Sum_Sum_1'0)
- [comm](?lemma=Tensor.Sum_Sum_1'0.eq.Sum_Sum_0'0)
-/
@[path, comm]
private lemma main
  [AddCommMonoid α]
-- given
  (X : Tensor α [m, n]) :
-- imply
  (X.sum 0).sum 0 = (X.sum 1).sum 0 := by
-- proof
  apply Eq.of.SEq
  apply Sum_Sum_0'0.as.Sum_Sum_1'0 (by grind)

@[path, comm]
private lemma ndarray
  [AddCommMonoid α]
-- given
  (X : NDArray α [m, n]) :
-- imply
  (X.sum 0).sum 0 = (X.sum 1).sum 0 := by
-- proof
  apply Eq.of.SEq
  apply Sum_Sum_0'0.as.Sum_Sum_1'0.ndarray (by grind)


-- created on 2026-07-23
-- updated on 2026-12-31
