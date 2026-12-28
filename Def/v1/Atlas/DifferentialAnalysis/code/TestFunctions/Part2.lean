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
public import Def.v1.Atlas.DifferentialAnalysis.code.TestFunctions
public import Structure.TestFunctions.ContDiffZeroAtInftyN.EuclideanSpaceRealFinComplex.ContDiffReal_ToZeroAtInftyContinuousMap.TendstoFun_NormIteratedFDerivReal_ToZeroAtInftyContinuousMap_CocompactEuclideanSpace_Fin

@[expose] public section

open scoped ZeroAtInfty
open Filter Topology


noncomputable section

namespace TestFunctions

variable (n : ℕ)

section RestrictionOfFunctionals

open ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

variable {U : Type*} [SeminormedAddCommGroup U] [NormedSpace 𝕜 U]

variable {n}

/-- The `C^k`-norm of an element of `ContDiffZeroAtInftyN n k`. -/
def ContDiffZeroAtInftyN.normCk {k : ℕ} (u : ContDiffZeroAtInftyN n k) : ℝ :=
  ckNorm n k ⇑u.toZeroAtInftyContinuousMap

section WeightedSpaces

variable (n : ℕ)

/-- The Japanese bracket `⟨x⟩ := √(1 + ‖x‖²)`, a smooth weight comparable to `‖x‖`
at infinity used to define weighted function spaces. -/
def japaneseBracket (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (1 + ‖x‖ ^ 2)

end WeightedSpaces
end RestrictionOfFunctionals
end TestFunctions
end
