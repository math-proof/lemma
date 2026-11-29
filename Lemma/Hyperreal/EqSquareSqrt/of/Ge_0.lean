import Initialize.Tactic.Attr.Basic
import Lemma.Hyperreal.UFn.of.All_UFn
import Instance.Algebra.Polynomial.Polyroots
open Hyperreal


@[path]
private lemma main
  {x : ℝ*}
-- given
  (h : x ≥ 0) :
-- imply
  (√x)² = x := by
-- proof
  revert h
  apply UFn.of.All_UFn x
  intro x h
  simp [Root.sqrt]
  apply Filter.Germ.coe_eq.mpr
  filter_upwards [h] with _ h
  exact Real.sq_sqrt h


-- created on 2025-12-10
