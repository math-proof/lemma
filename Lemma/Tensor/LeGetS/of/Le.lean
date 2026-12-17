import Lemma.Tensor.BFnGetS.of.BFn
import Lemma.Tensor.Le.is.LeDataS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.LeGetS.of.Le)
- [fin](?lemma=Tensor.LeGetS.of.Le.fin)
-/
@[path, fin]
private lemma main
  [LE α]
  {A B : Tensor α s}
-- given
  (h : A ≤ B)
  (i : Fin A.length) :
-- imply
  A[i] ≤ (B[i]'(GtLength i B)) :=
-- proof
  BFnGetS.of.BFn (R := LE.le) (R₀ := LE.le) Le.is.LeDataS h i

@[path]
private lemma ndarray
  [LE α]
  {A B : NDArray α s}
-- given
  (h : A ≤ B)
  (i : Fin A.length) :
-- imply
  A[i] ≤ (B[i]'(GtLength.ndarray i B)) :=
-- proof
  BFnGetS.of.BFn.ndarray (R := LE.le) (R₀ := LE.le) Le.is.LeDataS.ndarray h i


-- created on 2026-07-27
-- updated on 2026-12-17
