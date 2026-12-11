import Instance.HDiv.Function.Type.Function
import Instance.Data.Tensor.Defs.Part2


@[path]
private lemma main
  [Div α]
-- given
  (X : Tensor α s)
  (n : Tensor α []) :
-- imply
  (X / n).data = X.data / n.data[0] := by
-- proof
  aesop

@[path]
private lemma ndarray
  [Div α]
-- given
  (X : NDArray α s)
  (n : NDArray α []) :
-- imply
  (X / n).data = X.data / n.data ⟨0, by simp⟩ := by
-- proof
  rfl


-- created on 2025-09-24
-- updated on 2026-11-29
