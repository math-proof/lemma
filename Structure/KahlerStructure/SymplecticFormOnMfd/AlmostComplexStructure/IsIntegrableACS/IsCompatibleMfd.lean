/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/KahlerManifolds.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.GeometryOfManifolds.code.AlmostComplexManifolds.Part4
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.AlmostComplexManifolds
public import Lemma.Real.Atlas.v1.GeometryOfManifolds.code.ArnoldConjecture
public import Class.HasH1Injectivity.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold.CompactLagrangian
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds
public import Structure.IsIntegrableACS.All_EqNijenhuisTensorFieldJstr
public import Structure.IsCompatibleMfd.All_EqΩS.All_ImpNe_0GtΩ
@[expose] public section
open scoped Manifold


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- A Kähler structure on $M$: a symplectic form $\omega$ and an integrable almost complex structure $J$ that are compatible. -/
structure KahlerStructure
    (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ⊤ M] where
  ω : SymplecticFormOnMfd I M
  J : AlmostComplexStructure I M
  integrable : IsIntegrableACS J
  compatible : IsCompatibleMfd ω J
