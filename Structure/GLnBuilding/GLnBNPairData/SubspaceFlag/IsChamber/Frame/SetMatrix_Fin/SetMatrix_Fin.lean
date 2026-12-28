/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/SphericalBuilding/GLn.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.RelClasses
public import Mathlib.Data.Matrix.Basic
public import Def.v1.Atlas.Buildings.code.SphericalBuilding.GLn.Part2
public import Structure.GLnBuilding.Apartment.SubspaceFlag.All_IsCompatible
public import Structure.GLnBuilding.IsBuilding.All_Imp_ImpEqLengthChain_Sub_2Any_And_And_And_AndAll_In_ChainAndAllS.All_Any_AndAllS_IsCompatible.All_Function_Function_Imp_Imp_Imp_Imp_Any_AndBijective_AndAll_FunctionIsCompatibleS
@[expose] public section


namespace GLnBuilding

variable (k : Type*) [Field k] (n : ℕ)
/-- Data of a $BN$-pair for $\mathrm{GL}_n(k)$: a standard chamber, standard frame, and the
subgroups $B$ and $N$ (encoded as sets of matrices). -/
structure GLnBNPairData where
  stdFlag : SubspaceFlag k n
  stdFlag_chamber : IsChamber k n stdFlag
  stdFrame : Frame k n
  B : Set (Matrix (Fin n) (Fin n) k)
  N : Set (Matrix (Fin n) (Fin n) k)

end GLnBuilding
