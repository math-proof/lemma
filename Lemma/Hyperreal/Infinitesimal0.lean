module
public import Initialize.Tactic.Attr.Basic
public import Theorem.Hyperreal.Infinitesimal.is.All_LtAbs
open Hyperreal
public section


@[path]
private lemma main :
-- imply
  (0 : ℝ*) → 0 := by
-- proof
  apply Infinitesimal.of.All_LtAbs
  simp


-- created on 2025-12-09
-- updated on 2026-11-29
