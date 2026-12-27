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
@[expose] public section


namespace GeneralizedHecke

/-- The quotient datum $Ω = T / T_{\text{res}}$ as a chain of subgroup inclusions. -/
structure OmegaQuotient (G : Type*) [Group G] where
  torus : Subgroup G
  torusRestricted : Subgroup G
  le : torusRestricted ≤ torus

end GeneralizedHecke
