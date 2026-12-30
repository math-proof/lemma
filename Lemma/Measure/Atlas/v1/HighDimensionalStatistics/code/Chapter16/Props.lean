module
public import Mathlib
public import Initialize.Tactic.Attr.Basic
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter16.Props
open Metric Set
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false


/--
[prop_16_1_isCompact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter16/Props.lean)
-/
@[path]
private lemma main
  [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
  [CompleteSpace H]
  [Nontrivial H]
  {T : H →L[ℂ] H} :
-- imply
  IsCompact (spectrum ℂ T) :=
-- proof
  spectrum.isCompact T


/--
[prop_16_1_isCompact](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter16/Props.lean)
-/
public abbrev prop_16_1_isCompact := @_root_.main

/--
[prop_16_1_subset_closedBall](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter16/Props.lean)
-/
@[path]
private lemma prop_16_1_subset_closedBall_path
  [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
  [CompleteSpace H]
  [Nontrivial H]
  {T : H →L[ℂ] H} :
-- imply
  spectrum ℂ T ⊆ closedBall 0 ‖T‖ := by
-- proof
  intro k hk
  simp only [mem_closedBall, dist_zero_right]
  exact spectrum.norm_le_norm_of_mem hk


/--
[prop_16_1_subset_closedBall](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter16/Props.lean)
-/
public abbrev prop_16_1_subset_closedBall := @_root_.prop_16_1_subset_closedBall_path

/--
[prop_16_1](https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/Chapter16/Props.lean)
-/
@[path]
private lemma prop_16_1_path
  [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]
  [CompleteSpace H]
  [Nontrivial H]
  {T : H →L[ℂ] H} :
-- imply
  IsCompact (spectrum ℂ T) ∧ spectrum ℂ T ⊆ closedBall 0 ‖T‖ :=
-- proof
  ⟨main, prop_16_1_subset_closedBall_path⟩
/- Proposition 16.2: for a self-adjoint operator `A`, both endpoints of the
numerical range `m, M` lie in the spectrum, and the spectrum is real and
contained in the real interval `[m, M]`. -/


-- created on 2026-10-23
-- updated on 2026-12-30