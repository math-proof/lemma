import Lemma.Hyperreal.InfiniteDiv.Ne_0.Infinite
import Lemma.Hyperreal.InfinitesimalDiv.InfiniteDiv
open Hyperreal


@[path]
private lemma main
  {x : ℝ*}
-- given
  (r : ℝ)
  (h : x → ∞) :
-- imply
  (r / x) → 0 := by
-- proof
  if h_r : r = 0 then
    subst h_r
    simp
  else
    apply InfinitesimalDiv.InfiniteDiv
    apply InfiniteDiv.Ne_0.Infinite h h_r


-- created on 2025-12-16
-- updated on 2026-12-31
