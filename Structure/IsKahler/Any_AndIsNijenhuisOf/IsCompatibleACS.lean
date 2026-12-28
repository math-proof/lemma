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
public import Structure.NijenhuisTensor.FunctionVFFunctionVFS.All_Eq_NegΙInst
public import Structure.IsNijenhuisOf.All_Eq_SubSub_ΙInstJ_BracketHbr_J.All_Eq_SubSub_ΙInstJ_J_BracketHbr_J
public import Structure.IsIntegrable.All_EqΙInstNNij
@[expose] public section
open scoped Manifold
open DifferentialFormSpace


/-- A symplectic manifold $(M, \omega)$ together with $J$ is Kähler when $J$ is an integrable almost complex structure compatible with $\omega$. -/
structure IsKahler
    {Ω : ℕ → Type*} {VF : Type*} [inst : DifferentialFormSpace Ω VF]
    [HasLieBracket Ω VF]
    (S : SymplecticManifold Ω VF) (J : AlmostComplexStr (inst := inst)) : Prop where
  integrable : ∃ nij : NijenhuisTensor J, IsNijenhuisOf J nij ∧ IsIntegrable J nij
  compatible : IsCompatibleACS S J
