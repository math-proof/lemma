import Instance.Data.Tensor.Defs.Part2


@[path]
private lemma main
  [Mul α]
-- given
  (X : Tensor α s)
  (A : Tensor α []) :
-- imply
  X * A = X * A.data[0] := by
-- proof
  simp [HMul.hMul]

@[path]
private lemma ndarray
  [Mul α]
-- given
  (X : NDArray α s)
  (A : NDArray α []) :
-- imply
  X * A = X * A.data ⟨0, by simp⟩ := by
-- proof
  rfl


-- created on 2026-08-15
-- updated on 2026-12-11
