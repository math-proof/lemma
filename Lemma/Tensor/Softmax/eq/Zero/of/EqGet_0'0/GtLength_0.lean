import Lemma.Tensor.Softmax.eq.Zero
open Tensor


@[path]
private lemma main
  [ExpRing α]
-- given
  (h_s : s.length > 0)
  (h_0 : s[0] = 0)
  (X : Tensor α s) :
-- imply
  X.softmax 0 = 0 := by
-- proof
  match s with
  | [] =>
    simp at h_s
  | s₀ :: s =>
    subst h_0
    apply Softmax.eq.Zero

@[path]
private lemma ndarray
  [ExpRing α]
-- given
  (h_s : s.length > 0)
  (h_0 : s[0] = 0)
  (X : NDArray α s) :
-- imply
  X.softmax 0 = 0 := by
-- proof
  match s with
  | [] =>
    simp at h_s
  | s₀ :: s =>
    subst h_0
    apply Softmax.eq.Zero.ndarray


-- created on 2025-11-30
-- updated on 2026-12-21
