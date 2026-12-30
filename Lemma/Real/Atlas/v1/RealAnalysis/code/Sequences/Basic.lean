module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.RealAnalysis.code.Sequences.Basic
open Sequences
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[seq_converges_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Basic.lean)
-/
@[path]
private lemma main
  {x : ℕ → ℝ}
  {L : ℝ} :
-- imply
  Filter.Tendsto x Filter.atTop (nhds L) ↔ ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, |x n - L| < ε := by
-- proof
  rw [Metric.tendsto_atTop]
  simp_rw [Real.dist_eq]


/--
[seq_converges_iff](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Basic.lean)
-/
public abbrev Sequences.seq_converges_iff := @_root_.main



/--
[squeeze_theorem](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/RealAnalysis/code/Sequences/Basic.lean)
-/
@[path]
private lemma squeeze_theorem_path
  {a x b : ℕ → ℝ}
  {L : ℝ}
-- given
  (hab : ∀ n, a n ≤ x n)
  (hxb : ∀ n, x n ≤ b n)
  (ha : Filter.Tendsto a Filter.atTop (nhds L))
  (hb : Filter.Tendsto b Filter.atTop (nhds L)) :
-- imply
  Filter.Tendsto x Filter.atTop (nhds L) :=
-- proof
  tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb hab hxb


-- created on 2026-10-23
-- updated on 2026-12-30