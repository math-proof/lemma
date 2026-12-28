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
public import Structure.KahlerStructure.SymplecticFormOnMfd.AlmostComplexStructure.IsIntegrableACS.IsCompatibleMfd
@[expose] public section
open scoped Manifold
open DifferentialFormSpace


/-- The Nijenhuis tensor of an almost complex structure $J$, packaged as a bilinear vector-field-valued operation $N(U, V)$ that is antisymmetric on $1$-forms. -/
structure NijenhuisTensor
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    (J : AlmostComplexStr (inst := inst)) where
  N : VF → VF → VF
  antisymm : ∀ (u v : VF) (α : Ω 1),
    inst.ι (N u v) α = -(inst.ι (N v u) α)
