/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/AlmostComplexManifolds.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.CompatibleComplexStructures
public import Theorem.v1.Atlas.GeometryOfManifolds.code.CompatibleComplexStructures
public import Class.v1.Atlas.GeometryOfManifolds.code.TangentBundleDFS
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Def.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds
@[expose] public section
open DifferentialFormSpace SymplecticLinearAlgebra


/-- Witness that $\gamma : [0, 1] \to S$ is a **continuous path**: it is obtained by
normalizing a linear interpolation between two points in an ambient real vector space. -/
structure IsContinuousPath.{u} {S : Type u}
    (γ : Set.Icc (0 : ℝ) 1 → S) where
  AmbientSpace : Type u

  ambientAddCommGroup : AddCommGroup AmbientSpace
  ambientModule : @Module ℝ AmbientSpace _ (ambientAddCommGroup.toAddCommMonoid)
  start : AmbientSpace
  stop : AmbientSpace
  normalize : AmbientSpace → S
  path_eq : ∀ t : Set.Icc (0 : ℝ) 1,
    γ t = normalize
      (by letI := ambientAddCommGroup; letI := ambientModule
          exact (1 - t.val) • start + t.val • stop)
