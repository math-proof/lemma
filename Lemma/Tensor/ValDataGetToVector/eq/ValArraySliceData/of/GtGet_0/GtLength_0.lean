import Lemma.List.HeadD.eq.Get_0.of.GtLength_0
import Lemma.Tensor.ValDataGetToVector.eq.ValArraySliceData.of.Lt
open Tensor List


@[path]
private lemma main
  {s : List ℕ}
-- given
  (h₀ : s.length > 0)
  (h₁ : i < s[0])
  (X : Tensor α s) :
-- imply
  have : i < s.headD 1 := by rwa [← HeadD.eq.Get_0.of.GtLength_0] at h₁
  X.toVector[i].data.val = (X.data.array_slice (i * s.tail.prod) s.tail.prod).val := by
-- proof
  intro h_i
  cases s with
  | nil =>
    exact (Nat.lt_irrefl 0 h₀).elim
  | cons h_s t =>
    simp_all
    erw [← ValDataGetToVector.eq.ValArraySliceData.of.Lt]
    rfl

@[path]
private lemma ndarray
  {s : List ℕ}
-- given
  (h₀ : s.length > 0)
  (h₁ : i < s[0])
  (X : NDArray α s) :
-- imply
  have : i < s.headD 1 := by rwa [← HeadD.eq.Get_0.of.GtLength_0] at h₁
  Function.SEq (X.toVector[i].data)
    (Function.array_slice X.data (i * s.tail.prod) s.tail.prod) := by
-- proof
  intro h_i
  cases s with
  | nil =>
    exact (Nat.lt_irrefl 0 h₀).elim
  | cons h_s t =>
    simp_all
    exact ValDataGetToVector.eq.ValArraySliceData.of.Lt.ndarray h₁ X


-- created on 2025-06-29
-- updated on 2026-12-15
