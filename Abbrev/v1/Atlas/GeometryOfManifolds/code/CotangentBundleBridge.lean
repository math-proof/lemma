module
public import Def.v1.Atlas.GeometryOfManifolds.code.ManifoldDFS.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.ManifoldDFS
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Theorem.v1.Atlas.GeometryOfManifolds.code.CotangentBundleBridge
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Manifold ContDiff
open DifferentialFormSpace


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/CotangentBundleBridge.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
universe u


section CotangentBundleDFSTypes

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {H : Type u} [TopologicalSpace H]

variable (I : ModelWithCorners ℝ E H)

variable (M : Type u) [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I ∞ M]

/-- The model-with-corners for $T^*M$, namely $I \times \mathrm{id}_E$. -/
noncomputable abbrev cotangentBundleModel :
    ModelWithCorners ℝ (E × E) (ModelProd H E) :=
  I.prod (modelWithCornersSelf ℝ E)

/-- The space of differential $p$-forms on the cotangent bundle $T^*M$. -/
noncomputable abbrev CotangentBundleΩ (p : ℕ) : Type _ :=
  ManifoldΩ (cotangentBundleModel I) (CotangentBundle I M) p

/-- The space of vector fields on the cotangent bundle $T^*M$. -/
noncomputable abbrev CotangentBundleVF : Type _ :=
  ManifoldVF (cotangentBundleModel I) (CotangentBundle I M)

end CotangentBundleDFSTypes
