import Lemma.Tensor.GetMul.eq.MulGet
open Tensor


/--
attribute generated:
- [path](?lemma=Tensor.GetMul.eq.MulGet.of.GtGet_0.GtLength_0)
- [fin](?lemma=Tensor.GetMul.eq.MulGet.of.GtGet_0.GtLength_0.fin)
-/
@[path, fin]
private lemma main
  [Mul α]
-- given
  (h : s.length > 0)
  (h_i : i < s[0])
  (X : Tensor α s)
  (a : α):
-- imply
  have : i < (X * a).length := by rwa [Length.eq.Get_0.of.GtLength_0]
  (X * a)[i] = X[i]'(by rwa [Length.eq.Get_0.of.GtLength_0]) * a := by
-- proof
  cases s with
  | nil =>
    contradiction
  | cons s₀ s =>
    simp at h
    let i' : Fin s₀ := ⟨i, h_i⟩
    have h_i : i' = i := rfl
    have := GetMul.eq.MulGet.scalar X a i'
    simp_all
    grind

@[path]
private lemma ndarray
  [Mul α]
-- given
  (h : s.length > 0)
  (h_i : i < s[0])
  (X : NDArray α s)
  (a : α) :
-- imply
  have : i < (X * a).length := by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]
  (X * a)[i] = X[i]'(by rwa [Length.eq.Get_0.of.GtLength_0.ndarray]) * a := by
-- proof
  cases s with
  | nil =>
    contradiction
  | cons s₀ s =>
    simp at h
    let i' : Fin s₀ := ⟨i, h_i⟩
    have h_i : i' = i := rfl
    have := GetMul.eq.MulGet.ndarray_scalar X a i'
    simp_all
    grind


-- created on 2025-12-06
-- updated on 2026-12-23
