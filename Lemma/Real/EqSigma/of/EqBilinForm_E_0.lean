import Mathlib
import Initialize.Tactic.Attr.Basic
import Structure.v1.Atlas.Buildings.code.CoxeterGroup.BraidRelation
open Finset BigOperators CoxeterGroup


/--
[sigma_fixes_orthogonal](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/CoxeterGroup/BraidRelation.lean)
-/
@[path]
private lemma sigma_fixes_orthogonal_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s : B}
  {v : B → ℝ}
-- given
  (h : bilinForm M v (e s) = 0) :
-- imply
  sigma M s v = v := by
-- proof
  sorry
private lemma sigma_comp_fixes_orthogonal_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B}
  {v : B → ℝ}
-- given
  (hs : bilinForm M v (e s) = 0)
  (ht : bilinForm M v (e t) = 0) :
-- imply
  sigma M s (sigma M t v) = v := by
-- proof
  sorry
private lemma sigma_comp_e_s_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B} :
-- imply
  sigma M s (sigma M t (e s)) = fun u => (4 * formVal M s t ^ 2 - 1) * e s u - 2 * formVal M s t * e t u := by
-- proof
  sorry
private lemma sigma_comp_e_t_eq
  [DecidableEq B]
  [Fintype B]
  {M : CoxeterMatrix B}
  {s t : B} :
-- imply
  sigma M s (sigma M t (e t)) = fun u => 2 * formVal M s t * e s u - e t u := by
-- proof
  sorry


-- created on 2026-10-23
-- updated on 2026-12-31
