import Lemma.Hyperreal.InfinitesimalDiv.Infinitesimal
open Hyperreal


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : x → 0)
  (r : ℝ) :
-- imply
  (x * r) → 0 := by
-- proof
  have := InfinitesimalDiv.Infinitesimal h r⁻¹
  simp at this
  assumption


-- created on 2025-12-11
-- updated on 2026-12-31
