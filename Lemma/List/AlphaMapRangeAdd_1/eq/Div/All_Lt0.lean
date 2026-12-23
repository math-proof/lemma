import Lemma.List.All_ImpLt0_EqAlphaAppendMapRangeAdd_1.All_Lt0
open Finset Continuant List


@[path]
private lemma main
-- given
  (x : ℕ → ℝ)
  (h : ∀ i, 0 < x i)
  (n : ℕ) :
-- imply
  alpha ((List.range (n + 1)).map x) = H x (n + 1) / K x (n + 1) := by
-- proof
  cases n with
  | zero => simp [alpha, H, K]
  | succ n =>
    rw [List.range_succ (n := n + 1), List.map_append]
    exact All_ImpLt0_EqAlphaAppendMapRangeAdd_1.All_Lt0 x h n (h (n + 1))


-- created on 2026-10-07
