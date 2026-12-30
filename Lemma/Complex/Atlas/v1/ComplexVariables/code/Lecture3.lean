module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Finset BigOperators Complex Polynomial
open Complex
open scoped Polynomial ComplexConjugate
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[convexHull_finset_eq_convex_combinations](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture3.lean)
-/
@[path]
private lemma main
  {S : Finset ℂ} :
-- imply
  (convexHull ℝ (↑S : Set ℂ)) = { x : ℂ | ∃ w : ℂ → ℝ, (∀ a ∈ S, 0 ≤ w a) ∧ ∑ a ∈ S, w a = 1 ∧ ∑ a ∈ S, w a • a = x } := by
-- proof
  ext x
  exact Finset.mem_convexHull'
open Complex
open scoped Polynomial ComplexConjugate


/--
[convexHull_finset_eq_convex_combinations](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture3.lean)
-/
public abbrev convexHull_finset_eq_convex_combinations := @_root_.main

/--
[gauss_lucas](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ComplexVariables/code/Lecture3.lean)
-/
@[path]
private lemma gauss_lucas_path
  {P : ℂ[X]}
-- given
  (hP : 0 < P.degree) :
-- imply
  P.derivative.rootSet ℂ ⊆ convexHull ℝ (P.rootSet ℂ) :=
-- proof
  rootSet_derivative_subset_convexHull_rootSet hP


-- created on 2026-10-23
-- updated on 2026-12-30