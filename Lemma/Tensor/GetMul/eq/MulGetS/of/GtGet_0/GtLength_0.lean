import Lemma.Tensor.GetMul.eq.MulGetS
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetMul.eq.MulGetS.of.GtGet_0.GtLength_0)
- [fin](?lemma=Tensor.GetMul.eq.MulGetS.of.GtGet_0.GtLength_0.fin)
-/
@[path, fin]
private lemma main
  [Mul α]
-- given
  (h : s.length > 0)
  (h_i : i < s[0])
  (A B : Tensor α s) :
-- imply
  (A * B)[i]'(by rwa [Length.eq.Get_0.of.GtLength_0]) = A[i]'(by rwa [Length.eq.Get_0.of.GtLength_0]) * B[i]'(by rwa [Length.eq.Get_0.of.GtLength_0]) := by
-- proof
  cases s with
  | nil =>
    contradiction
  | cons s₀ s =>
    simp at h
    let i' : Fin s₀ := ⟨i, h_i⟩
    have h_i : i' = i := rfl
    have := GetMul.eq.MulGetS A B i'
    simp_all
    grind

@[path]
private lemma ndarray
  [Mul α]
-- given
  (h : s.length > 0)
  (h_i : i < s[0])
  (A B : NDArray α s) :
-- imply
  (A * B)[i]'(by simpa [Length.eq.Get_0.of.GtLength_0.ndarray h] using h_i) = A[i]'(by simpa [Length.eq.Get_0.of.GtLength_0.ndarray h] using h_i) * B[i]'(by simpa [Length.eq.Get_0.of.GtLength_0.ndarray h] using h_i) := by
-- proof
  cases s with
  | nil =>
    simp at h
  | cons s₀ s =>
    rfl


-- created on 2025-07-01
-- updated on 2026-12-21
