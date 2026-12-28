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
public import Def.v1.Atlas.LieGroups.code.DModuleApplications
public import Structure.OrbitRepPair.SetX.InOrbitOrbits.X.InBasepointOrbit.Type.GroupComponentGroup.FunctionStabilizerK_BasepointComponentGroup.SurjectiveQuotientMap.Type.AddCommGroup.ModuleComplex.RepresentationComplexComponentGroup.IsIrreducible
@[expose] public section


structure IrredKEquivDModule (S : SmoothVarietyWithGroupAction) where
  carrier : Type*
  [addCommGroup : AddCommGroup carrier]
  [moduleC : Module ℂ carrier]
  [moduleDX : Module S.DX carrier]
  [mulActionK : MulAction S.K carrier]
  equivariance : ∀ (k : S.K) (d : S.DX) (m : carrier),
    k • (d • m) = (k • d) • (k • m)
  isIrreducible : IsSimpleModule S.DX carrier
