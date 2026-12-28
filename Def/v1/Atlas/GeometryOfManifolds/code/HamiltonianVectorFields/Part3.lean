/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/HamiltonianVectorFields.lean -/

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
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.SymplecticManifolds
public import Def.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part2
public import Structure.FluxData.Nat1.EqDInstRepresentative0.All_IsExact'VFSubRepresentativeΙInstXTIso_Ω

@[expose] public section

set_option autoImplicit false

open DifferentialFormSpace


/-- A symplectic isotopy $\varphi_t$ is **Hamiltonian** if its generating vector field $X_t$ is a
Hamiltonian vector field for every $t$. -/
def SymplecticIsotopy.IsHamiltonian
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    {S : SymplecticManifold Ω VF}
    (iso : SymplecticIsotopy S) : Prop :=
  ∀ t, IsHamiltonianVectorField S (iso.X_t t)

