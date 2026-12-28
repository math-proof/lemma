/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/DifferentialAnalysis/code/TestFunctions.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Def.v1.Atlas.DifferentialAnalysis.code.TestFunctions.Part3
public import Structure.TestFunctions.SchwartzTestFunctionSpace.FunctionEuclideanSpaceRealFin_Complex.Any_All_EqToFunS
open scoped ZeroAtInfty
open Filter Topology


@[expose] public noncomputable section

namespace TestFunctions

variable (n : ℕ)

section RestrictionOfFunctionals

open ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace 𝕜 U]

variable {n}

section SchwartzSpace

variable (n : ℕ)

/-- Standard Schwartz space `𝓢(ℝⁿ, ℂ)` abbreviation. -/
abbrev schwartzSpace (n : ℕ) := SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ

end SchwartzSpace
end RestrictionOfFunctionals
end TestFunctions
end
