import Lemma.Hyperreal.EqSquareSqrt.Ge_0
import Lemma.Nat.Ge.of.Gt
open Nat Hyperreal


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : x > 0) :
-- imply
  (√x)² = x := by
-- proof
  have := Ge.of.Gt h
  apply EqSquareSqrt.Ge_0 this


-- created on 2025-12-10
-- updated on 2026-12-30
