module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Polynomial Set
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[weierstrass_approximation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter4/Weierstrass.lean)
-/
@[path]
private lemma main
  {f : ℝ → ℝ}
  {ε : ℝ}
-- given
  (hf : ContinuousOn f (Icc 0 1))
  (hε : 0 < ε) :
-- imply
  ∃ p : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - f x| ≤ ε := by
-- proof
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf ε hε
  exact ⟨p, fun x hx => le_of_lt (hp x hx)⟩


/--
[weierstrass_approximation](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/Chapter4/Weierstrass.lean)
-/
public abbrev Weierstrass.weierstrass_approximation := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-30