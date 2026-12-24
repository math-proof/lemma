import Lemma.Tensor.TUnsqueeze_Length.as.Unsqueeze
open Bool Tensor


@[path]
private lemma main
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α [n]) :
-- imply
  (X.unsqueeze 1)ᵀ = X.unsqueeze 0 := by
-- proof
  have := TUnsqueeze_Length.as.Unsqueeze X
  simp at this
  apply Eq.of.SEq this

@[path]
private lemma ndarray
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [n]) :
-- imply
  (X.unsqueeze 1).T = X.unsqueeze 0 := by
-- proof
  have := TUnsqueeze_Length.as.Unsqueeze.ndarray X
  simp at this
  apply Eq.of.SEq this

@[path]
private lemma deux
  [Mul α] [Add α] [Zero α]
-- given
  (X : Tensor α [m, n]) :
-- imply
  (X.unsqueeze 2)ᵀ = X.unsqueeze 1 := by
-- proof
  have := TUnsqueeze_Length.as.Unsqueeze X
  simp at this
  apply Eq.of.SEq this

@[path]
private lemma ndarray_deux
  [Mul α] [Add α] [Zero α]
-- given
  (X : NDArray α [m, n]) :
-- imply
  (X.unsqueeze 2).T = X.unsqueeze 1 := by
-- proof
  have := TUnsqueeze_Length.as.Unsqueeze.ndarray X
  simp at this
  apply Eq.of.SEq this


-- created on 2026-07-11
-- updated on 2026-12-24
