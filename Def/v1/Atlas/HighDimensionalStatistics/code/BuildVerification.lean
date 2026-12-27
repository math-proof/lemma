module
public import Theorem.v1.Atlas.HighDimensionalStatistics.code.Chapter1.Thm_1_6
public import Theorem.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter1.Thm_1_6
public import Theorem.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter3.Thm_3_3
public import Theorem.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter4.Thm_4_4
public import Theorem.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter5.Thm_5_9
public import Theorem.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter16.Props
public import Theorem.Measure.Atlas.v1.HighDimensionalStatistics.code.Chapter2.Thm_2_2
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter3.Thm_3_3
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter4.Thm_4_4
public import Theorem.v1.Atlas.HighDimensionalStatistics.code.Chapter5.Thm_5_9
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter10.Schwartz_Repr.Part2
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter11.Defs_and_Props.Part3
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter12.MicrolocalAnalysis.Part3
public import Def.v1.Atlas.HighDimensionalStatistics.code.Chapter16.Props


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/HighDimensionalStatistics/code/BuildVerification.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-- Sentinel value confirming that the per-chapter top-level files for
the Rigollet "High-Dimensional Statistics" formalization all compile and link
together via the imports above. -/
def Rigollet.buildOk : Bool := true

