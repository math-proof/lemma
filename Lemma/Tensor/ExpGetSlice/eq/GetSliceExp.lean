import Lemma.Tensor.MapGetSlice.eq.GetSliceMap
import Instance.Data.Tensor.Exp
open Exp Tensor


/--
attribute generated:
- [path](?lemma=Tensor.ExpGetSlice.eq.GetSliceExp)
- [comm](?lemma=Tensor.GetSliceExp.eq.ExpGetSlice)
-/
@[path, comm]
private lemma main
  [Exp α]
-- given
  (X : Tensor α (n :: s))
  (S : Slice) :
-- imply
  exp (X.getSlice S) = (exp X).getSlice S := by
-- proof
  change (X.getSlice S).map Exp.exp = (X.map Exp.exp).getSlice S
  rw [MapGetSlice.eq.GetSliceMap]

@[path, comm]
private lemma ndarray
  [Exp α]
-- given
  (X : NDArray α (n :: s))
  (S : Slice) :
-- imply
  exp (X.getSlice S) = (exp X).getSlice S := by
-- proof
  rfl


-- created on 2026-08-14
-- updated on 2026-12-20
