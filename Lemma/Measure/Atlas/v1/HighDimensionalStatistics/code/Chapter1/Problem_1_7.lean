import Mathlib
import Initialize.Tactic.Attr.Basic
import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter1.Problem_1_7
open Set Metric IsEpsilonSeparated
open scoped NNReal ENNReal


/--
[subset_set](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Problem_1_7.lean)
-/
@[path]
private lemma main
  [PseudoMetricSpace α]
  {K S : Set α}
  {ε : ℝ}
-- given
  (h : IsEpsilonSeparated K S ε) :
-- imply
  S ⊆ K :=
-- proof
  h.1

/--
[empty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Problem_1_7.lean)
-/
@[path]
private lemma left
  [PseudoMetricSpace α]
  {K : Set α}
  {ε : ℝ} :
-- imply
  IsEpsilonSeparated K ∅ ε :=
-- proof
  ⟨empty_subset K, pairwise_empty _⟩


lemma IsEpsilonSeparated.subset_set
  [PseudoMetricSpace α]
  {K S : Set α}
  {ε : ℝ}
-- given
  (h : IsEpsilonSeparated K S ε) :
-- imply
  S ⊆ K := by
-- proof
  exact main h


lemma IsEpsilonSeparated.empty
  [PseudoMetricSpace α]
  {K : Set α}
  {ε : ℝ} :
-- imply
  IsEpsilonSeparated K ∅ ε := by
-- proof
  exact left


-- created on 2026-10-23
