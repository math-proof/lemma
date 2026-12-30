import Lemma.Tensor.Dot
import Lemma.Tensor.GetDot.eq.DotGet
import Lemma.Tensor.DotT.eq.Dot
open Bool Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetDot.eq.Dot_GetT)
- [fin](?lemma=Tensor.GetDot.eq.Dot_GetT.fin)
-/
@[path, fin]
private lemma main
  [CommMagma α] [AddCommMonoid α]
-- given
  (A : Tensor α [n])
  (X : Tensor α [n, m])
  (j : Fin m) :
-- imply
  (A ⬝ᵥ X)[j]'(j.isLt) = A ⬝ᵥ Xᵀ[j] := by
-- proof
  simp [GetElem.getElem]
  have h_dot := GetDot.eq.DotGet.une.fin Xᵀ A j
  simp at h_dot
  have h_dot := h_dot.trans (Tensor.Dot.comm (Xᵀ.get j) A)
  symm at h_dot ⊢
  apply h_dot.trans
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength
  apply SEq.of.Eq
  apply DotT.eq.Dot

@[path]
private lemma ndarray
  [CommMagma α] [AddCommMonoid α]
-- given
  (A : NDArray α [n])
  (X : NDArray α [n, m])
  (j : Fin m) :
-- imply
  (A ⬝ᵥ X)[j]'(j.isLt) = A ⬝ᵥ X.T[j] := by
-- proof
  simp [GetElem.getElem]
  have h_dot := GetDot.eq.DotGet.ndarray_une X.T A j
  simp at h_dot
  have h_dot := h_dot.trans (Tensor.Dot.ndarray_Comm (X.T.get j) A)
  symm at h_dot ⊢
  apply h_dot.trans
  apply Eq.of.SEq
  apply SEqGetS.of.SEq.GtLength.ndarray
  apply SEq.of.Eq
  apply DotT.eq.Dot.ndarray


-- created on 2026-07-30
-- updated on 2026-12-30
