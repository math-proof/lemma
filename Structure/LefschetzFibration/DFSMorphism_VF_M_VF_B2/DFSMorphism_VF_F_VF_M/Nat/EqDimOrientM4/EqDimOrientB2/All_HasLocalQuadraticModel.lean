/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/LefschetzPencils.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.HodgeTheory
public import Structure.v1.Atlas.GeometryOfManifolds.code.DifferentialForms
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds
public import Structure.GraphSetup.DFSMorphism_VF_P_VF₁.DFSMorphism_VF_P_VF₂.DFSMorphism_VF₁_VF₂.DFSMorphism_VF₁_VF_P.Nat.Nat.EqDimM₁DimM₂.All_EqPullback_Pullback.All_EqPullbackS
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Def.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils
public import Class.IsOriented.FunctionNat.Type.DifferentialFormSpace
@[expose] public section
open DifferentialFormSpace


/-- A **Lefschetz fibration** $f: M^4 \to \Sigma^2$ between oriented manifolds with a
finite set of isolated critical points, each locally modeled in oriented complex
coordinates as $\mathbb{C}^2 \to \mathbb{C}$, $(z_1, z_2) \mapsto z_1^2 + z_2^2$.

Carries:
- the map $f$,
- inclusion of a generic fiber,
- a finite list of critical points, and
- at each critical point, an instance of `HasLocalQuadraticModel`. -/
structure LefschetzFibration
    {Ω_M : ℕ → Type*} {VF_M : Type*}
    {Ω_B2 : ℕ → Type*} {VF_B2 : Type*}
    {Ω_F : ℕ → Type*} {VF_F : Type*}
    [inst_M : DifferentialFormSpace Ω_M VF_M]
    [inst_B2 : DifferentialFormSpace Ω_B2 VF_B2]
    [inst_F : DifferentialFormSpace Ω_F VF_F]
    [orientM : IsOriented Ω_M VF_M]
    [orientB : IsOriented Ω_B2 VF_B2] where
  f : DFSMorphism Ω_M VF_M Ω_B2 VF_B2
  genericFiberInclusion : DFSMorphism Ω_F VF_F Ω_M VF_M
  numCriticalPoints : ℕ
  dim_total_eq : orientM.dim = 4
  dim_base_eq : orientB.dim = 2
  hasLocalModel : ∀ (_ : Fin numCriticalPoints),
    HasLocalQuadraticModel (inst_M := inst_M) (inst_B2 := inst_B2) f
