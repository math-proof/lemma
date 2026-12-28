/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/ArnoldConjecture.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.HamiltonianVectorFields.Part3
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HamiltonianVectorFields
public import Def.v1.Atlas.GeometryOfManifolds.code.ArnoldConjecture.Part3
@[expose] public section
open DifferentialFormSpace


/-- The symplectic action functional $\mathcal{A}_H: \mathcal{L}M \to \mathbb{R}$ on a loop space,
whose critical points correspond to 1-periodic orbits of the Hamiltonian flow (and hence to fixed
points of $\varphi$). -/
structure ActionFunctional
    {Ω : ℕ → Type*} {VF : Type*}
    [inst : DifferentialFormSpace Ω VF]
    (S : SymplecticManifold Ω VF)
    (f : HamiltonianDiffeomorphism S) where
  LoopSpace : Type
  action : LoopSpace → ℝ
  CriticalPoint : Type
  critToLoop : CriticalPoint → LoopSpace
  critEval : CriticalPoint → Ω 0 → ℝ
  crit_is_periodic : ∀ (c : CriticalPoint) (g : Ω 0),
    critEval c (f.φ.pullback g) = critEval c g
  critEval_injective : Function.Injective critEval
