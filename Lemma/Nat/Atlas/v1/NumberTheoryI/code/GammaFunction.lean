module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open Complex Real
open scoped FourierTransform
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[gaussian_fourier_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GammaFunction.lean)
-/
@[path]
private lemma main :
-- imply
  (𝓕 fun (x : ℝ) ↦ cexp (-(π : ℂ) * (x : ℂ) ^ 2)) = fun (y : ℝ) ↦ cexp (-(π : ℂ) * (y : ℂ) ^ 2) := by
-- proof
  have := fourier_gaussian_pi (b := 1) (by simp : (0 : ℝ) < (1 : ℂ).re)
  simp only [mul_one, div_one, one_cpow, one_div, one_mul] at this
  exact this


/--
[gaussian_fourier_self](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/NumberTheoryI/code/GammaFunction.lean)
-/
public abbrev Nat.Atlas.v1.NumberTheoryI.code.GammaFunction.gaussian_fourier_self := @_root_.main


-- created on 2026-10-23
-- updated on 2026-12-29
