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
@[expose] public section
open DifferentialFormSpace


/-- Data of the Kodaira–Thurston manifold: a compact symplectic $4$-manifold with $b_1 = 3$ (odd), hence not Kähler. -/
structure KodairaThurstonManifold where
  Ω : ℕ → Type*
  VF : Type*
  inst : DifferentialFormSpace Ω VF
  compact : @IsCompactSymplectic Ω VF inst
  bracket : @HasLieBracket Ω VF inst
  symplectic : @SymplecticManifold Ω VF inst
  J : @AlmostComplexStr Ω VF inst
  hodge : @HasHodgeNumbers Ω VF inst
  betti_one_eq_three : hodge.betti 1 = 3
