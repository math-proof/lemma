/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicGeometryI/code/ProjectiveQCohProperties.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.AlgebraicGeometryI.code.ProjectiveQCohProperties
@[expose] public section
open CategoryTheory Limits AlgebraicGeometry


namespace ProjectiveQCohProperties.ZGradedModule

universe u
variable {A : Type u} [CommRing A] {σ : Type u} [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
section
variable {𝒜}
/-- A short exact sequence `0 → M₁ → M₂ → M₃ → 0` of graded modules. -/
structure SES (M₁ M₂ M₃ : ZGradedModule 𝒜) where
  f : M₁.carrier →ₗ[A] M₂.carrier
  g : M₂.carrier →ₗ[A] M₃.carrier
  f_injective : Function.Injective f
  g_surjective : Function.Surjective g
  exact : LinearMap.ker g = LinearMap.range f
end

end ProjectiveQCohProperties.ZGradedModule
