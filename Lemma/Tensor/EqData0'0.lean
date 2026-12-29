module
public import Instance.Zero.Tensor


@[path]
private lemma main
  [Zero α]
-- given
  (s : List ℕ) :
-- imply
  (0 : Tensor α s).data = 0 := by
-- proof
  rfl

@[path]
private lemma ndarray
  [Zero α]
-- given
  (s : List ℕ) :
-- imply
  (0 : NDArray α s).data = 0 := by
-- proof
  rfl


-- created on 2025-06-22
-- updated on 2026-12-29

