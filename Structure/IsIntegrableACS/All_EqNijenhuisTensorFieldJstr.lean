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
@[expose] public section
open scoped Manifold


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- An almost complex structure is integrable (i.e., a complex structure) when its Nijenhuis tensor vanishes identically. -/
structure IsIntegrableACS [IsManifold I ⊤ M]
    (Jstr : AlmostComplexStructure I M) : Prop where
  nijenhuis_vanishes : ∀ (U V : ∀ x : M, TangentSpace I x) (x : M),
    nijenhuisTensorField Jstr U V x = 0
