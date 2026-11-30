import Instance.Data.Tensor.Defs.Part2


@[path]
private lemma main
  [Div α]
-- given
  (X : Tensor α s)
  (A : Tensor α []) :
-- imply
  X / A = X / A.data[0] := by
-- proof
  simp [HDiv.hDiv]

@[path]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α s)
  (A : NDArray α []) :
-- imply
  X / A = X / A.data ⟨0, by simp⟩ := by
-- proof
  rfl


-- created on 2025-09-26
-- updated on 2026-11-29
