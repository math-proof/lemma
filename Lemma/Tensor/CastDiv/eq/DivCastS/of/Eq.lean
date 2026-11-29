import Instance.Data.Tensor.Defs.Part2


@[path]
private lemma main
  [Div α]
-- given
  (h : s = s')
  (X Y : Tensor α s) :
-- imply
  have h := congrArg (Tensor α) h
  cast h (X / Y) = cast h X / cast h Y := by
-- proof
  aesop

@[path]
private lemma ndarray
  [Div α]
-- given
  (h : s = s')
  (X Y : NDArray α s) :
-- imply
  have h := congrArg (NDArray α) h
  cast h (X / Y) = cast h X / cast h Y := by
-- proof
  aesop


-- created on 2026-08-12
-- updated on 2026-11-29
