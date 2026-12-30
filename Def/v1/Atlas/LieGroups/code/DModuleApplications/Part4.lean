/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/DModuleApplications.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Irreducible
public import Class.v1.Atlas.LieGroups.code.DModuleApplications
public import Structure.HCGKModule.Type.AddCommGroupCarrier.ModuleComplexCarrier.LieRingModule𝔤_Carrier.LieModuleComplex𝔤_Carrier.MulActionK_Carrier.FunctionZUg_Complex

@[expose] public section

noncomputable section

attribute [instance] SmoothVarietyWithGroupAction.grpK

attribute [instance] SmoothVarietyWithGroupAction.topK

attribute [instance] SmoothVarietyWithGroupAction.connK

attribute [instance] SmoothVarietyWithGroupAction.actKX

attribute [instance] SmoothVarietyWithGroupAction.ringDX

attribute [instance] SmoothVarietyWithGroupAction.algebraDX

attribute [instance] SmoothVarietyWithGroupAction.actKDX

attribute [instance] OrbitRepPair.addCommGroupV

attribute [instance] OrbitRepPair.moduleV

attribute [instance] OrbitRepPair.compGrpGroup

attribute [instance] IrredKEquivDModule.addCommGroup

attribute [instance] IrredKEquivDModule.moduleC

attribute [instance] IrredKEquivDModule.moduleDX

attribute [instance] IrredKEquivDModule.mulActionK

attribute [instance] HarishChandraData.grpG

attribute [instance] HarishChandraData.grpK

attribute [instance] HarishChandraData.lieRing𝔤

attribute [instance] HarishChandraData.lieAlgebra𝔤

attribute [instance] HarishChandraData.actK𝓕

attribute [instance] HarishChandraData.grpW

attribute [instance] HarishChandraData.fintypeW

attribute [instance] HarishChandraData.commRingZ

attribute [instance] HarishChandraData.algebraZ

attribute [instance] HarishChandraData.dotActionW

attribute [instance] HCGKModule.addCommGroup

attribute [instance] HCGKModule.module

attribute [instance] HCGKModule.lieRingModule

attribute [instance] HCGKModule.lieModule

attribute [instance] HCGKModule.mulAction

def HCGKModule.IsGKSubmodule {D : HarishChandraData} (M : HCGKModule D)
    (W : Submodule ℂ M.carrier) : Prop :=
  (∀ (X : D.𝔤) (m : M.carrier), m ∈ W → ⁅X, m⁆ ∈ W) ∧
  (∀ (k : D.K) (m : M.carrier), m ∈ W → k • m ∈ W)

def HCGKModule.IsIrreducible {D : HarishChandraData} (M : HCGKModule D) : Prop :=
  Nontrivial M.carrier ∧
  ∀ W : Submodule ℂ M.carrier, M.IsGKSubmodule W → W = ⊥ ∨ W = ⊤

end
