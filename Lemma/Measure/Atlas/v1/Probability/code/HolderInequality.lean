module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open MeasureTheory ENNReal NNReal
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[holder_inequality](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/TheoryOfProbability/code/HolderInequality.lean)
-/
@[path]
private lemma main
  [MeasurableSpace α]
  {μ : Measure α}
  {p q : ℝ}
  {f g : α → ℝ}
-- given
  (hpq : p.HolderConjugate q)
  (hf : MemLp f (ENNReal.ofReal p) μ)
  (hg : MemLp g (ENNReal.ofReal q) μ) :
-- imply
  ∫ x, |f x * g x| ∂μ ≤ (∫ x, |f x| ^ p ∂μ) ^ (1 / p) * (∫ x, |g x| ^ q ∂μ) ^ (1 / q) := by
-- proof
  have h1 : ∀ x, |f x * g x| = ‖f x‖ * ‖g x‖ := by
    intro x
    rw [abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : ∀ x, |f x| ^ p = ‖f x‖ ^ p := by
    intro x
    rw [Real.norm_eq_abs]
  have h3 : ∀ x, |g x| ^ q = ‖g x‖ ^ q := by
    intro x
    rw [Real.norm_eq_abs]
  simp_rw [h1, h2, h3]
  exact integral_mul_norm_le_Lp_mul_Lq hpq hf hg


-- created on 2026-10-23
-- updated on 2026-12-30