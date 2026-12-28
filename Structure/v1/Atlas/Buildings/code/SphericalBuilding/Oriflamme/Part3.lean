/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/Oriflamme.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Determinant
public import Def.v1.Atlas.Buildings.code.GeometricAlgebra.ExtendingIsometries
public import Lemma.Submodule.OfEq.eq.M.of.Eq
public import Theorem.Submodule.Any_EqAndAll_Eq_V.of.IsSubspaceIsometry.EqOrthogonalBilinFormTop_Bot.All_Eq
public import Def.v1.Atlas.Buildings.code.SphericalBuilding.Oriflamme.Part4
public import Structure.Oriflamme.BNPairData.SetSimeq.SetSimeq.SubsetBorelSetOriflammeIsometryGroup.SubsetFrameStabSetOriflammeIsometryGroup.OriflammeChamber.All_EqMap_ToLinearMap_ChainChamber.All_EqMap_ToLinearMap_Top₁Chamber.All_EqMap_ToLinearMap_Top₂Chamber.OriflammeFrame.All_Any_EqMap_ToLinearMap_LinesFrame.All_Any_Eq_Trans_Trans


public section

namespace Oriflamme

variable (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
         (B : LinearMap.BilinForm k V) (n : ℕ)

end Oriflamme
