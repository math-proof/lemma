/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/HeckeAlgebra/HeckeStructureTheorem.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Def.v1.Atlas.Buildings.code.HeckeAlgebra.HeckeStructureTheorem
public import Structure.FullBNPairContext.Type.Ring.Algebra.Type.Ring.Algebra.Function.Function.Function.FunctionProd.BasisProd.All_Eq_Ch_full.All_EqCh_full_Ch.All_EqCh_full_InclCh_o.Function_Function.All_EqOmegaConj1.All_EqOmegaConjS.All_EqOmegaConj_1.All_Eq_MulOmegaConjS.All_EqMulChS_ChMul.All_EqIncl_MulInclS.EqCh_1.EqCh_o_1.EqIncl_1

@[expose] public section

universe u


noncomputable section

open Module

section GoalTwentyThree

attribute [instance] FullBNPairContext.algH FullBNPairContext.ringH
  FullBNPairContext.algHo FullBNPairContext.ringHo


namespace FullBNPairContext

variable {k : Type u} [CommRing k] {Ω : Type u} [Group Ω] {W : Type u} [Group W]

variable (ctx : FullBNPairContext k Ω W)


/-- Joint-basis factorization: $T_{(σ,w)} = \mathrm{ch}_Ω(σ) · \iota(\mathrm{ch}_o(w))$. -/
def structureIso : ctx.H ≃ₗ[k] (Ω × W →₀ k) :=
  ctx.H_basis.repr

end FullBNPairContext
end GoalTwentyThree
end
