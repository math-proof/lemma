import Instance.XEq.Tensor


@[path]
private lemma main
  [XEq α]
  {A B : NDArray α s}
-- given
  (h : A ≈ B) :
-- imply
  (A.toTorch : Torch.Tensor α s) ≈ B.toTorch := by
-- proof
  have roundtrip (X : NDArray α s) : X.toTorch.toNDArray = X := by
    cases X
    simp [NDArray.toTorch, Torch.Tensor.toNDArray]
  change A.toTorch.toNDArray ≈ B.toTorch.toNDArray
  simpa only [roundtrip] using h


-- created on 2027-01-01
