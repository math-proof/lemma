module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.Analysis.SpecialFunctions.Gamma.Digamma.Part3
public import Notation.Algebra.Power


/--
[Digamma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Gamma/Digamma.lean)
-/
@[path]
private lemma main :
-- imply
  Summable (fun j : ℕ => 1 / ((j : ℝ) + 1)²) := by
-- proof
  apply Real.summable_one_div_add_nat_succ_sq

/--
[Digamma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Gamma/Digamma.lean)
-/
@[path]
private lemma has_sum_digamma_series_is
  {x : ℝ}
-- given
  (hx : x > 0) :
-- imply
  HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) - 1 / (x + (j : ℝ) + 1))
    (deriv (fun t => Real.log (Real.Gamma t)) (x + 1)
      + Real.eulerMascheroniConstant) := by
-- proof
  apply Real.hasSum_digamma_series x hx

/--
[Digamma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Gamma/Digamma.lean)
-/
@[path]
private lemma has_deriv_at_tsum_digamma_series_is
  {y : ℝ}
-- given
  (hy : y > 0) :
-- imply
  HasDerivAt (fun z => ∑' j : ℕ, (1 / ((j : ℝ) + 1) - 1 / (z + (j : ℝ) + 1)))
    (∑' j : ℕ, 1 / (y + (j : ℝ) + 1)²) y := by
-- proof
  apply Real.hasDerivAt_tsum_digamma_series y hy

/--
[Digamma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Gamma/Digamma.lean)
-/
@[path]
private lemma deriv_deriv_log_gamma_add_one_eq
  {y : ℝ}
-- given
  (hy : y > 0) :
-- imply
  deriv (deriv (fun t => Real.log (Real.Gamma t))) (y + 1)
    = ∑' j : ℕ, 1 / (y + (j : ℝ) + 1)² := by
-- proof
  apply Real.deriv_deriv_log_Gamma_add_one y hy

/--
[Digamma](https://github.com/facebookresearch/atlas-lean/blob/main/MathlibExt/Analysis/SpecialFunctions/Gamma/Digamma.lean)
-/
@[path]
private lemma deriv_log_gamma_eq
  {u : ℝ}
-- given
  (hu : u > 0) :
-- imply
  deriv (fun t => Real.log (Real.Gamma t)) u
    = deriv Real.Gamma u / Real.Gamma u := by
-- proof
  apply Real.deriv_log_Gamma u hu


-- created on 2026-10-11
-- updated on 2026-12-05
