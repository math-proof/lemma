import Lemma.Tensor.Length
import Lemma.Tensor.XEq.is.All_XEqGetS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.XEqGetS.of.XEq.GtLength)
- [fin](?lemma=Tensor.XEqGetS.of.XEq.GtLength.fin)
-/
@[path, fin]
private lemma main
  [XEq α]
  {A B : Tensor α s}
  {i : ℕ}
-- given
  (h₀ : A.length > i)
  (h₁ : A ≈ B) :
-- imply
  A[i] ≈ B[i]'(by rwa [Length A B] at h₀) := by
-- proof
  match s with
  | [] =>
    simp [Tensor.length] at h₀
  | m :: s' =>
    simp [Tensor.length] at h₀ ⊢
    exact All_XEqGetS.of.XEq h₁ ⟨i, by omega⟩

@[path]
private lemma ndarray
  [XEq α]
  {A B : NDArray α s}
  {i : ℕ}
-- given
  (h₀ : A.length > i)
  (h₁ : A ≈ B) :
-- imply
  A[i] ≈ B[i]'(by rwa [Length.ndarray A B] at h₀) := by
-- proof
  match s with
  | [] =>
    simp [NDArray.length] at h₀
  | m :: s' =>
    simp [NDArray.length] at h₀ ⊢
    exact All_XEqGetS.of.XEq.ndarray h₁ ⟨i, by omega⟩


-- created on 2026-07-21
-- updated on 2026-12-20
