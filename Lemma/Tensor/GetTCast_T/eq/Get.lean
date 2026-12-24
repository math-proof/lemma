import Lemma.List.EqSwap_0'1
import Lemma.Tensor.EqTT
import Lemma.Tensor.SEqGetS.of.SEq.GtLength
import Lemma.Tensor.TCast.as.T.of.Eq
open Bool List Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetTCast_T.eq.Get)
- [fin](?lemma=Tensor.GetTCast_T.eq.Get.fin)
-/
@[path, fin]
private lemma main
-- given
  (X : Tensor α [m, n])
  (i : Fin m) :
-- imply
  (cast (congrArg (Tensor α) (EqSwap_0'1 m n)) Xᵀ)ᵀ[i] = X[i] := by
-- proof
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength i.isLt
  apply (TCast.as.T.of.Eq (EqSwap_0'1 m n) Xᵀ).trans
  apply SEq.of.Eq
  apply EqTT

@[path]
private lemma ndarray
-- given
  (X : NDArray α [m, n])
  (i : Fin m) :
-- imply
  (cast (congrArg (NDArray α) (EqSwap_0'1 m n)) X.T).T[i] = X[i] := by
-- proof
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength.ndarray i.isLt
  apply (TCast.as.T.of.Eq.ndarray (EqSwap_0'1 m n) X.T).trans
  apply SEq.of.Eq
  apply EqTT.ndarray


-- created on 2026-08-17
-- updated on 2026-12-23
