/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/Counterexamples.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Def.v1.Atlas.GeometryOfManifolds.code.KahlerManifolds.Part2
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.KahlerManifolds
public import Theorem.Real.Atlas.v1.GeometryOfManifolds.code.AdvancedKahler
public import Class.HasSymplecticHypersurface.FunctionNat.Type.DifferentialFormSpace.SymplecticManifold
public import Def.v1.Atlas.GeometryOfManifolds.code.Counterexamples.Part5
public import Structure.KodairaThurstonManifold.FunctionNat.Type.DifferentialFormSpace_VF.IsCompactSymplectic_VFInst.HasLieBracket_VFInst.SymplecticManifold_VFInst.AlmostComplexStr_VFInst.HasHodgeNumbers_VFInst.EqBettiHodge13
@[expose] public section
open DifferentialFormSpace


/-- Data witnessing the connected sum $\mathbb{CP}^2 \# \mathbb{CP}^2 \# \mathbb{CP}^2$: a smooth $4$-manifold which is neither symplectic nor complex (no integrable almost complex structure). -/
structure CP2TripleSumData where
  Ω : ℕ → Type*
  VF : Type*
  inst : DifferentialFormSpace Ω VF
  J : @AlmostComplexStr Ω VF inst
  not_symplectic : ¬ Nonempty (@SymplecticManifold Ω VF inst)
  not_complex : ∀ (J' : @AlmostComplexStr Ω VF inst)
       (nij : @NijenhuisTensor Ω VF inst J'),
       ¬ @IsIntegrable Ω VF inst J' nij
