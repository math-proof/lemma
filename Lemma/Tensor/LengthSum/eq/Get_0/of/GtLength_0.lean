import Instance.Data.Tensor.Tensor


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (h : s.length > 0)
  (X : Tensor α (s₀ :: s)) :
-- imply
  (X.sum 0).length = s[0] := by
-- proof
  apply Tensor.Length.eq.Get_0.of.GtLength_0 h

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (h : s.length > 0)
  (X : NDArray α (s₀ :: s)) :
-- imply
  (X.sum 0).length = s[0] := by
-- proof
  apply Tensor.Length.eq.Get_0.of.GtLength_0.ndarray h


-- created on 2025-11-01
-- updated on 2026-12-10
