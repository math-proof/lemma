/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/Generalized.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Def.v1.Atlas.Buildings.code.HeckeAlgebra.Generalized
public import Structure.GeneralizedHecke.HeckeAlgebraData.Subgroup.Type.FunctionCarrierFunctionCarrierS.carrier.Function_FunctionCarrierS.FunctionCarrierFunctionCarrierS.carrier.All_EqConvolutionS.All_EqConvolution1.All_EqConvolution_1.All_Eq_AddConvolutionS.All_Eq_AddConvolutionS.All_Eq_Smul_Convolution
public import Structure.GeneralizedHecke.OmegaQuotient.Subgroup.Subgroup.LeTorusRestrictedTorus
public import Structure.GeneralizedHecke.SemidirectDecomposition.Subgroup.Subgroup.LeTorusRestrictedNormalizerN.Function.Function
@[expose] public section


namespace GeneralizedHecke

/-- Data of a convolution embedding $Ω → H$ into a $k$-algebra: the character map
`ch` is a $k$-linearly independent monoid homomorphism. -/
structure OmegaConvolutionData (k : Type u) [CommRing k]
    (Ω : Type u) [Group Ω] where
  H : Type u
  [ringH : Ring H]
  [algH : Algebra k H]
  ch : Ω → H
  ch_mul : ∀ σ τ : Ω, ch σ * ch τ = ch (σ * τ)
  ch_one : ch 1 = (1 : H)
  ch_linearIndependent : LinearIndependent k ch

end GeneralizedHecke
