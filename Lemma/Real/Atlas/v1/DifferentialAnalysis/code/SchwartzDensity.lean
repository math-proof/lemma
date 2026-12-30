module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Theorem.v1.Atlas.DifferentialAnalysis.code.SchwartzDensity
open SchwartzDensity
open scoped ENNReal
open MeasureTheory
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[schwartz_dense_Lp](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/SchwartzDensity.lean)
-/
@[path]
private lemma main
  {n : ℕ}
  {p : ENNReal}
  [Fact (1 ≤ p)]
-- given
  (hp : p ≠ ⊤) :
-- imply
  DenseRange (SchwartzMap.toLpCLM (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) ℂ p volume) :=
-- proof
  SchwartzMap.denseRange_toLpCLM hp


-- created on 2026-10-23
-- updated on 2026-12-30