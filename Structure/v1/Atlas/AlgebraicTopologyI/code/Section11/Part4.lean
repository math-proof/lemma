/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section11.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Def.v1.Atlas.AlgebraicTopologyI.code.Section1.Part3
public import Lemma.Set.Atlas.v1.AlgebraicTopologyI.code.Section1
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Algebra.Exact
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.Module.Prod
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section11.Part3
public import Structure.EilenbergSteenrod.IsExcisiveTriple.Subset_Sub.SubsetClosure_InteriorSub
public import Structure.EilenbergSteenrod.HomologyTheory.FunctionIntFunctionTopPairType.All_AddCommGroup.All_FunctionMapOfPairs.All_EqMap_Id.All_Eq_CompMapS.All_Function.All_EqCompS.All_FunctionAreHomotopic.All_Function_BijectiveMap_ExcisionInclusion.All_Exact_Map_InclusionSubToSpace.All_ExactMapS.All_ExactMapAdd_1InclusionSpaceToPair_Boundary.All_FunctionNe_0Subsingleton.All_BijectiveToAddMonoidFun_Map_CoproductInclusion
public section

open Set Topology

universe u


namespace EilenbergSteenrod

attribute [instance] TopPair.instTop

attribute [scoped instance] HomologyTheory.instAddCommGroup

end EilenbergSteenrod
