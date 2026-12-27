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


/-- A submanifold $W \hookrightarrow M$ is **symplectic** when the pullback $i^*\omega$ remains
non-degenerate on $W$, i.e. $X \mapsto \iota_X (i^*\omega)$ is injective on $\mathfrak{X}(W)$. -/
structure IsSymplecticSubmanifold
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_W : ℕ → Type*} {VF_W : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_W : DifferentialFormSpace Ω_W VF_W]
    (S : SymplecticManifold Ω_M VF_M)
    (i : DFSMorphism Ω_W VF_W Ω_M VF_M) : Prop where
  restriction_nondegenerate :
    Function.Injective (fun (X : VF_W) => inst_W.ι X (i.pullback S.ω))
