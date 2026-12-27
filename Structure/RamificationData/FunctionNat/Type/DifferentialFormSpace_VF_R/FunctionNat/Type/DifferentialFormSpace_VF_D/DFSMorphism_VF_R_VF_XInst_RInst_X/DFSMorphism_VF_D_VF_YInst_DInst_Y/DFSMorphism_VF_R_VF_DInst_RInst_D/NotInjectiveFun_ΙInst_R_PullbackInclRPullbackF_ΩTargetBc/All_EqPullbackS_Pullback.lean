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
public import Structure.v1.Atlas.GeometryOfManifolds.code.SymplecticManifolds.Part3
public import Def.v1.Atlas.GeometryOfManifolds.code.HodgeTheory.Part12
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Structure.v1.Atlas.GeometryOfManifolds.code.LefschetzPencils.Part6
public import Class.BranchedCoverPerturbationData.FunctionNat.Type.DifferentialFormSpace.Nat2.Nat2.Real
public import Structure.HasAdjunctionData.Nat.Int.Int.Int.Int.EqChern_tangentSub2Mul_Genus.EqChern_normalSelfIntersection.EqC₁_evalAddChern_tangentChern_normal
@[expose] public section
open DifferentialFormSpace


/-- Data for the **ramification locus** $R \subset X$ of a symplectic branched cover
$f: X \to Y$ and its image $D \subset Y$ (the branch divisor): inclusions $R
\hookrightarrow X$ and $D \hookrightarrow Y$, the restricted map $f|_R: R \to D$,
the property that $f^*\omega_Y$ degenerates along $R$, and the factorization
$f \circ \mathrm{incl}_R = \mathrm{incl}_D \circ (f|_R)$. -/
structure RamificationData
    {Ω_X : ℕ → Type*} {VF_X : Type*}
    {Ω_Y : ℕ → Type*} {VF_Y : Type*}
    [inst_X : DifferentialFormSpace Ω_X VF_X]
    [inst_Y : DifferentialFormSpace Ω_Y VF_Y]
    (bc : SymplecticBranchedCovering (inst_X := inst_X) (inst_Y := inst_Y)) where
  Ω_R : ℕ → Type*
  VF_R : Type*
  [inst_R : DifferentialFormSpace Ω_R VF_R]
  Ω_D : ℕ → Type*
  VF_D : Type*
  [inst_D : DifferentialFormSpace Ω_D VF_D]
  inclR : @DFSMorphism Ω_R VF_R Ω_X VF_X inst_R inst_X
  inclD : @DFSMorphism Ω_D VF_D Ω_Y VF_Y inst_D inst_Y
  fRestrict : @DFSMorphism Ω_R VF_R Ω_D VF_D inst_R inst_D
  pullback_degenerate_on_R :
    ¬ Function.Injective (fun (v : VF_R) =>
        inst_R.ι v (inclR.pullback (bc.f.pullback bc.target.ω)))
  factorization : ∀ {p : ℕ} (α : Ω_Y p),
    inclR.pullback (bc.f.pullback α) = fRestrict.pullback (inclD.pullback α)
