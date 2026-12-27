/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section9.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.HomologySequence
public import Theorem.v1.Atlas.AlgebraicTopologyI.code.Section11
public import Theorem.Set.Atlas.v1.AlgebraicTopologyI.code.Section11
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section11.Part2
public import Def.v1.Atlas.AlgebraicTopologyI.code.Section9.Part2
public import Structure.FiveLemma.HomologyLadder.FunctionInt.FunctionInt.FunctionInt.FunctionInt.FunctionInt.FunctionInt.All_AddCommGroupHA.All_AddCommGroupHB.All_AddCommGroupHC.All_AddCommGroupHA'.All_AddCommGroupHB'.All_AddCommGroupHC'.All_FunctionHA_HB.All_FunctionHB_HC.All_FunctionHCAdd_1HA.All_FunctionHA'_HB'.All_FunctionHB'_HC'.All_FunctionHC'Add_1HA'.All_FunctionHA_HA'.All_FunctionHB_HB'.All_FunctionHC_HC'.All_ExactIMap_PMap.All_ExactPMapAdd_1.All_Exact_IMap.All_ExactIMap'_PMap'.All_ExactPMap'Add_1.All_Exact_IMap'.All_EqCompS.All_EqCompS.All_EqCompS
public import Structure.FiveLemma.LongExactLadder.FunctionInt.FunctionInt.FunctionInt.FunctionInt.FunctionInt.FunctionInt.All_AddCommGroup.All_AddCommGroup.All_AddCommGroup.All_AddCommGroup.All_AddCommGroup.All_AddCommGroup.All_Function.All_Function.All_Function.All_Function.All_Function.All_Function.All_Function.All_Function.All_Function.All_Exact.All_Exact.All_Exact.All_Exact.All_Exact.All_Exact.All_EqCompS.All_EqCompS.All_EqCompS

@[expose] public section

open CategoryTheory EilenbergSteenrod


namespace FiveLemma

variable {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Type*}

variable [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃]
  [AddCommGroup A₄] [AddCommGroup A₅]

variable [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃]
  [AddCommGroup B₄] [AddCommGroup B₅]

attribute [instance] HomologyLadder.grpHA HomologyLadder.grpHB HomologyLadder.grpHC
  HomologyLadder.grpHA' HomologyLadder.grpHB' HomologyLadder.grpHC'

attribute [instance] LongExactLadder.grpA LongExactLadder.grpA' LongExactLadder.grpB
  LongExactLadder.grpB' LongExactLadder.grpC LongExactLadder.grpC'

namespace LongExactLadder

variable (L : LongExactLadder)

/-- Forgetting the subspace data: a map of pairs `(X, A) → (Y, B)` induces a map between
the trivial pairs `(X, ∅) → (Y, ∅)`. Used in the Eilenberg–Steenrod packaging. -/
def MapOfPairs.toSpaceMap {P Q : EilenbergSteenrod.TopPair} (f : EilenbergSteenrod.MapOfPairs P Q) :
    EilenbergSteenrod.MapOfPairs (EilenbergSteenrod.TopPair.ofSpace P.space) (EilenbergSteenrod.TopPair.ofSpace Q.space) where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  mapsTo := fun _ h => h.elim

end LongExactLadder
end FiveLemma
