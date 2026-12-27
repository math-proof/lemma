/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/LieGroups/code/NilpotentCone.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.CartanSubalgebra
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Rank
public import Mathlib.Algebra.Lie.CartanExists
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.UniversalEnveloping
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Basic
public import Mathlib.Topology.Irreducible
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Def.v1.Atlas.LieGroups.code.NilpotentCone.Part2
public import Structure.LieAlgebra.RootSystemData.Nat.Lt0RankVal.EqRankValRankComplex.FunctionFinRankVal.FunctionFinRankVal.FunctionFinRankVal.Type.All_EqU2045simpleRootVector_SimpleCorootVector.All_NeSimpleRootVector_0.All_NeSimpleCorootVector_0.EqFinrank_LieCentralizerComplex_HalfSumPosCorootsRank.All_ImpEqU2045halfSumPosCoroots.All_NotEvenFinrankComplex
@[expose] public section
open scoped LieAlgebra
open Set


namespace LieAlgebra

variable (R : Type*) [CommRing R]
variable (L : Type*) [LieRing L] [LieAlgebra R L]
variable {R L}
variable [Module.Finite R L] [Module.Free R L]
section
variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤] [Module.Free ℂ 𝔤]
structure IsPrincipalSl2Triple (h e f : 𝔤) extends IsSl2Triple h e f where
  rootData : RootSystemData 𝔤
  e_eq_sum : e = ∑ i, rootData.simpleRootVector i
  h_eq_two_rho : h = (2 : ℂ) • rootData.halfSumPosCoroots
  e_nilpotent : IsNilpotentElement ℂ 𝔤 e
end

end LieAlgebra
