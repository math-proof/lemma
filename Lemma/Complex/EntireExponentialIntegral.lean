module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.EntireExponentialIntegral
open Set
open Complex
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[hasDerivAt_einTerm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
@[path]
private lemma main (n : ℕ) (z : ℂ) :
  HasDerivAt (einTerm n)
    ((-1 : ℂ) ^ n * z ^ n / ((n + 1).factorial : ℂ)) z :=
  hasDerivAt_einTerm n z


/--
[hasDerivAt_einTerm](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
public abbrev hasDerivAt_einTerm_eq := @_root_.main


/--
[einTerm_deriv_norm_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
@[path]
private lemma einTerm_deriv_norm_le_eq_path {R : ℝ} {z : ℂ}
  (hz : ‖z‖ < R) (n : ℕ) :
  ‖(-1 : ℂ) ^ n * z ^ n / ((n + 1).factorial : ℂ)‖ ≤
    R ^ n / n.factorial :=
  einTerm_deriv_norm_le hz n


/--
[einTerm_deriv_norm_le](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
public abbrev einTerm_deriv_norm_le_eq := @_root_.einTerm_deriv_norm_le_eq_path


/--
[EntireExponentialIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
@[path]
private lemma hasDerivAt_ein_eq_path
-- given
  (z : ℂ) :
-- imply
  HasDerivAt Complex.ein
    (∑' n : ℕ, (-1 : ℂ) ^ n * z ^ n / ((n + 1).factorial : ℂ)) z :=
-- proof
  hasDerivAt_ein z


/--
[EntireExponentialIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
public abbrev hasDerivAt_ein_eq := @_root_.hasDerivAt_ein_eq_path


/--
[EntireExponentialIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
@[path]
private lemma differentiable_ein_eq_path :
-- imply
  Differentiable ℂ Complex.ein :=
-- proof
  differentiable_ein


/--
[EntireExponentialIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
public abbrev differentiable_ein_eq := @_root_.differentiable_ein_eq_path


/--
[EntireExponentialIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
@[path]
private lemma analyticOnNhd_ein_eq_path :
-- imply
  AnalyticOnNhd ℂ Complex.ein Set.univ :=
-- proof
  analyticOnNhd_ein


/--
[EntireExponentialIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
public abbrev analyticOnNhd_ein_eq := @_root_.analyticOnNhd_ein_eq_path


/--
[exp_tail](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
@[path]
private lemma exp_tail_eq_path (z : ℂ) :
  (∑' n : ℕ, (-z) ^ (n + 1) / ((n + 1).factorial : ℂ)) =
    Complex.exp (-z) - 1 :=
  exp_tail z


/--
[exp_tail](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
public abbrev exp_tail_eq := @_root_.exp_tail_eq_path


/--
[EntireExponentialIntegral](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/EntireExponentialIntegral.lean)
-/
@[path]
private lemma mul_deriv_ein_eq_path
-- given
  (z : ℂ) :
-- imply
  z * deriv Complex.ein z = 1 - Complex.exp (-z) :=
-- proof
  mul_deriv_ein z


-- created on 2026-10-11
-- updated on 2026-12-30