import Instance.Data.Tensor.Defs.Part3


/--
attribute generated:
- [path](?lemma=Tensor.Coe.eq.Map)
- [comm](?lemma=Tensor.Coe.eq.Map)
-/
@[path, comm]
private lemma main
  [Coe α β]
-- given
  (X : Tensor α s) :
-- imply
  (X : Tensor β s) = X.map Coe.coe := by
-- proof
  cases X
  simp [Tensor.map]

@[path, comm]
private lemma ndarray
  [Coe α β]
-- given
  (X : NDArray α s) :
-- imply
  (X : NDArray β s) = X.map Coe.coe := by
-- proof
  cases X
  simp [NDArray.map]


-- created on 2026-07-28
-- updated on 2026-11-29
