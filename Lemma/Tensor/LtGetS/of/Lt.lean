import Lemma.Tensor.BFnGetS.of.BFn
import Lemma.Tensor.Lt.is.LtDataS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.LtGetS.of.Lt)
- [fin](?lemma=Tensor.LtGetS.of.Lt.fin)
-/
@[path, fin]
private lemma main
  [LT α]
  {A B : Tensor α s}
-- given
  (h : A < B)
  (i : Fin A.length) :
-- imply
  A[i] < (B[i]'(GtLength i B)) :=
-- proof
  BFnGetS.of.BFn (R := LT.lt) (R₀ := LT.lt) Lt.is.LtDataS h i

@[path]
private lemma ndarray
  [LT α]
  {A B : NDArray α s}
-- given
  (h : A < B)
  (i : Fin A.length) :
-- imply
  A[i] < (B[i]'(GtLength.ndarray i B)) :=
-- proof
  BFnGetS.of.BFn.ndarray (R := LT.lt) (R₀ := LT.lt) Lt.is.LtDataS.ndarray h i


-- created on 2026-07-27
-- updated on 2026-12-17
