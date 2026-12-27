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
@[expose] public section


namespace GeneralizedHecke

/-- Abstract semidirect-product decomposition data for $N$ inside $G$ as a product of
$W$ and $Ω$, with chosen projections to each factor. -/
structure SemidirectDecomposition (G W Ω : Type*) [Group G] [Group W] [Group Ω] where
  normalizerN : Subgroup G
  torusRestricted : Subgroup G
  le : torusRestricted ≤ normalizerN
  projW : G → W
  projΩ : G → Ω

end GeneralizedHecke
