import Lemma.Tensor.SumSoftmax.eq.One.of.Get.gt.Zero
import Lemma.Tensor.SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0
open Tensor


@[path]
private lemma main
  [NeZero (n : ℕ)]
-- given
  (X : Torch.Tensor ℝ [m, n]) :
-- imply
  X.softmax.sum = 1 :=
-- proof
  SumSoftmax.eq.One.of.Get.gt.Zero (i := ⟨1, by simp⟩) (NeZero.pos n) X

@[path]
private lemma ndarray
  [NeZero (n : ℕ)]
-- given
  (X : NDArray ℝ [m, n]) :
-- imply
  X.softmax.sum = 1 :=
-- proof
  SumSoftmax.eq.One.of.Get_SubLength_1.gt.Zero.GtLength_0.ndarray (by simp) (NeZero.pos n) X


-- created on 2023-03-18
-- updated on 2027-01-02
