module
public import Def.v1.Atlas.LieGroups.code.KFiniteProps.Part4
public import Theorem.Complex.inner.of.IsUnitary
public import Theorem.Set.Dense_KFiniteSubspace.of.IsAdmissible
public import Theorem.Complex.ConvolutionOp.eq.Integral_MulConvolutionKernel
public import Structure.v1.Atlas.LieGroups.code.HarishChandraFunctor
public import Def.v1.Atlas.LieGroups.code.ContinuousRep.Part3
public import Theorem.Complex.IsStronglyContinuousToMonoidHom
public import Theorem.Complex.IsKFinite0
public import Theorem.Real.GetToMonoidHom.in.SmoothSubspace.of.In_SmoothSubspace
public import Lemma.Real.IsSmoothVector0
public import Lemma.Complex.Eq_Sum_Mul
public import Def.v1.Atlas.LieGroups.code.KFinite.Part3
public import Def.v1.Atlas.LieGroups.code.SmoothVectors
public import Def.v1.Atlas.LieGroups.code.IsotypicPeterWeyl.Part3
public import Theorem.v1.Atlas.LieGroups.code.SmoothVectorsProps
public import Def.v1.Atlas.LieGroups.code.CompactMeasures
public import Theorem.v1.Atlas.LieGroups.code.PlancherelCompact
public import Abbrev.PlancherelCompact.Type.Type


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/KFiniteDenseAudit.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
section Verification

open ContinuousRep


#check @kFiniteSubspace_dense

#check @measureRep_exists


#check @PlancherelCompact.kfinite_dense_in_rep
#check @PlancherelCompact.leftRegularRep_CK
#check @PlancherelCompact.isKFinite_leftReg_implies_isKFiniteFunction
#check @PlancherelCompact.kfinite_functions_uniformly_dense
#check @PlancherelCompact.kfinite_dense_in_continuous
#check @PlancherelCompact.kfinite_ck_dense
#check @PlancherelCompact.kfinite_functions_smooth_dense

end Verification
