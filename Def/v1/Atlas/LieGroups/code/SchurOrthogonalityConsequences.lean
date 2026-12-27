module
public import Def.v1.Atlas.LieGroups.code.SchurOrthogonality
public import Lemma.Matrix.EqGetTraceSum
public import Theorem.Complex.ConvolutionOp.eq.Integral_MulConvolutionKernel
public import Def.v1.Atlas.LieGroups.code.ContinuousRep.Part3
public import Theorem.Complex.IsStronglyContinuousToMonoidHom
public import Theorem.Complex.IsKFinite0
public import Theorem.Real.GetToMonoidHom.in.SmoothSubspace.of.In_SmoothSubspace
public import Lemma.Real.IsSmoothVector0
public import Lemma.Complex.Eq_Sum_Mul
public import Def.v1.Atlas.LieGroups.code.KFinite.Part3
public import Def.v1.Atlas.LieGroups.code.SmoothVectors
public import Def.v1.Atlas.LieGroups.code.KFiniteProps.Part4
public import Def.v1.Atlas.LieGroups.code.IsotypicPeterWeyl.Part3
public import Theorem.v1.Atlas.LieGroups.code.SmoothVectorsProps
public import Def.v1.Atlas.LieGroups.code.CompactMeasures
public import Theorem.v1.Atlas.LieGroups.code.PlancherelCompact
public import Abbrev.PlancherelCompact.Type.Type


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/SchurOrthogonalityConsequences.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
noncomputable section

open MeasureTheory ContinuousRep

open scoped ComplexConjugate

section ConvolutionFormula

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [μ.IsHaarMeasure]

def convolution (φ₁ φ₂ : K → ℂ) : K → ℂ :=
  fun z => ∫ y : K, φ₁ (z * y⁻¹) * φ₂ y ∂μ

def KFiniteFunctionSubspace :
    Submodule ℂ (K → ℂ) :=
  ⨆ (ρ : IrrFinDimRep K), MatrixCoefficientSubspace K ρ.rep

end ConvolutionFormula
end
