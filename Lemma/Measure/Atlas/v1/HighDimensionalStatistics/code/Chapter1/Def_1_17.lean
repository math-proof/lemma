module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter1.Def_1_17
open Set Metric
open scoped NNReal
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[empty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_17.lean)
-/
@[path]
private lemma main
  [PseudoMetricSpace α]
  {K N : Set α}
  {ε : ℝ}
  {ε : ℝ} :
-- imply
  IsEpsilonNet (∅ : Set α) ∅ ε :=
-- proof
  ⟨Subset.rfl, fun _ hz => absurd hz (by simp)⟩


/--
[empty](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_17.lean)
-/
public abbrev IsEpsilonNet.empty := @_root_.main



/--
[subset_set](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_17.lean)
-/
@[path]
private lemma subset_set_path
  [PseudoMetricSpace α]
  {K N : Set α}
  {ε : ℝ}
-- given
  (h : IsEpsilonNet K N ε) :
-- imply
  N ⊆ K :=
-- proof
  h.1


/--
[subset_set](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_17.lean)
-/
public abbrev IsEpsilonNet.subset_set := @_root_.subset_set_path



/--
[exists_dist_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_17.lean)
-/
@[path]
private lemma exists_dist_le_path
  [PseudoMetricSpace α]
  {K N : Set α}
  {ε : ℝ}
  {z : α}
-- given
  (h : IsEpsilonNet K N ε)
  (hz : z ∈ K) :
-- imply
  ∃ x ∈ N, dist x z ≤ ε :=
-- proof
  h.2 z hz


/--
[exists_dist_le](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_17.lean)
-/
public abbrev IsEpsilonNet.exists_dist_le := @_root_.exists_dist_le_path



/--
[anti](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter1/Def_1_17.lean)
-/
@[path]
private lemma anti_path
  [PseudoMetricSpace α]
  {K N : Set α}
  {ε : ℝ}
  {K' : Set α}
-- given
  (h : IsEpsilonNet K N ε)
  (hK' : K' ⊆ K)
  (hN : N ⊆ K') :
-- imply
  IsEpsilonNet K' N ε :=
-- proof
  ⟨hN, fun z hz => h.2 z (hK' hz)⟩


-- created on 2026-10-23
-- updated on 2026-12-30