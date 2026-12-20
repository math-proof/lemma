import Lemma.Tensor.EqTFnS.of.Eq.GtLength
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.SEqGetS.of.SEq.GtLength)
- [fin](?lemma=Tensor.SEqGetS.of.SEq.GtLength.fin)
-/
@[path, fin]
private lemma main
  {A : Tensor α s}
  {B : Tensor α s'}
  {i : ℕ}
-- given
  (h₀ : A.length > i)
  (h₁ : A ≃ B) :
-- imply
  A[i] ≃ B[i]'(by rwa [Length.of.SEq h₁] at h₀) := by
-- proof
  apply EqTFnS.of.Eq.GtLength.tensor h₀ h₁ (fun s X i => X.get i)

@[path]
private lemma ndarray
  {A : NDArray α s}
  {B : NDArray α s'}
  {i : ℕ}
-- given
  (h₀ : A.length > i)
  (h₁ : A ≃ B) :
-- imply
  A[i] ≃ B[i]'(by rwa [Length.of.SEq.ndarray h₁] at h₀) := by
-- proof
  apply EqTFnS.of.Eq.GtLength.ndarray_tensor h₀ h₁ (fun s X i => X.get i)


-- created on 2025-06-29
-- updated on 2026-12-20
