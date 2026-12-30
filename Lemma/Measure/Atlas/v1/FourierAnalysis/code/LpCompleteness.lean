module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
open MeasureTheory
open scoped ENNReal
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[lp_banach_space](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/LpCompleteness.lean)
-/
@[path]
private lemma main
  [MeasurableSpace X]
  {μ : Measure X}
  [NormedAddCommGroup E]
  [CompleteSpace E]
  {p : ENNReal}
  [hp : Fact (1 ≤ p)] :
-- imply
  CompleteSpace (Lp E p μ) :=
-- proof
  inferInstance


/--
[lp_banach_space](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/LpCompleteness.lean)
-/
public abbrev LpCompleteness.lp_banach_space := @_root_.main



/--
[smooth_compactSupport_dense_Lp_Rn](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/FourierAnalysis/code/LpCompleteness.lean)
-/
@[path]
private lemma smooth_compactSupport_dense_Lp_Rn_path
  {n : ℕ}
  {p : ENNReal}
  [hp : Fact (1 ≤ p)]
-- given
  (hp_top : p ≠ ⊤) :
-- imply
  Dense {f : Lp ℂ p (volume : Measure (EuclideanSpace ℝ (Fin n))) | ∃ (g : EuclideanSpace ℝ (Fin n) → ℂ), f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ (⊤ : ℕ∞) g} :=
-- proof
  MeasureTheory.Lp.dense_hasCompactSupport_contDiff hp_top


-- created on 2026-10-23
-- updated on 2026-12-30