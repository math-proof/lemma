module
public import Theorem.Hyperreal.Infinitesimal.of.InfinitesimalSubDiv.Infinitesimal
open Hyperreal
public section


@[path]
private lemma main
  [NeZero (d : ℕ)]
  {a b : ℝ*}
-- given
  (h_a : a → 0)
  (h_b : ¬(b → 0)) :
-- imply
  ¬((a / b - d) → 0) :=
-- proof
  mt (Infinitesimal.of.InfinitesimalSubDiv.Infinitesimal (d := d) h_a) h_b


-- created on 2025-12-09
-- updated on 2026-11-29
