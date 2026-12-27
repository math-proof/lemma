/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/SymplecticManifolds.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
@[expose] public section
open DifferentialFormSpace


/-- A submanifold $L \hookrightarrow M$ is **Lagrangian** when $i^*\omega = 0$ and $\dim L =
\tfrac{1}{2}\dim M$, i.e. $L$ is isotropic of maximal dimension. -/
structure IsLagrangianSubmanifold
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_L : ℕ → Type*} {VF_L : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_L : DifferentialFormSpace Ω_L VF_L]
    (S : SymplecticManifold Ω_M VF_M)
    (i : DFSMorphism Ω_L VF_L Ω_M VF_M)
    (dimM : ℕ) (dimL : ℕ) : Prop where
  restriction_zero : i.pullback S.ω = 0
  half_dim : 2 * dimL = dimM
