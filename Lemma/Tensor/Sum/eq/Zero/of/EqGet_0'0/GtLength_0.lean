import Lemma.Tensor.Sum.eq.Zero
open Tensor


@[path]
private lemma main
  [Add α] [Zero α]
-- given
  (h_s : s.length > 0)
  (h_0 : s[0] = 0)
  (X : Tensor α s) :
-- imply
  X.sum 0 = 0 := by
-- proof
  match s with
  | [] =>
    simp at h_s
  | s₀ :: s =>
    subst h_0
    apply Sum.eq.Zero

@[path]
private lemma ndarray
  [Add α] [Zero α]
-- given
  (h_s : s.length > 0)
  (h_0 : s[0] = 0)
  (X : NDArray α s) :
-- imply
  X.sum 0 = 0 := by
-- proof
  match s with
  | [] =>
    simp at h_s
  | s₀ :: s =>
    subst h_0
    apply Sum.eq.Zero.ndarray


-- created on 2025-11-15
-- updated on 2026-12-15
