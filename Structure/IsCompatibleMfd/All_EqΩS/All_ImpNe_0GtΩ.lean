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
@[expose] public section
open scoped Manifold


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
/-- $J$ is compatible with $\omega$: $\omega(JU, JV) = \omega(U, V)$ and $\omega(u, Ju) > 0$ for $u \ne 0$ (taming). -/
structure IsCompatibleMfd [IsManifold I ⊤ M]
    (ω : SymplecticFormOnMfd I M) (Jstr : AlmostComplexStructure I M) : Prop where
  preserves : ∀ (x : M) (u v : TangentSpace I x),
    ω.ω x (Jstr.J x u) (Jstr.J x v) = ω.ω x u v
  taming : ∀ (x : M) (u : TangentSpace I x), u ≠ 0 → ω.ω x u (Jstr.J x u) > 0
