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
structure RootSystemData (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [Module.Finite ℂ 𝔤] [Module.Free ℂ 𝔤] where
  rankVal : ℕ
  rank_pos : 0 < rankVal
  rank_eq : rankVal = LieAlgebra.rank ℂ 𝔤
  simpleRootVector : Fin rankVal → 𝔤
  simpleCorootVector : Fin rankVal → 𝔤
  simpleCoroot : Fin rankVal → 𝔤
  halfSumPosCoroots : 𝔤
  lie_simpleRootVector_simpleCorootVector :
    ∀ i j : Fin rankVal,
      ⁅simpleRootVector i, simpleCorootVector j⁆ =
        if i = j then simpleCoroot i else 0
  simpleRootVector_ne_zero : ∀ i : Fin rankVal, simpleRootVector i ≠ 0
  simpleCorootVector_ne_zero : ∀ i : Fin rankVal, simpleCorootVector i ≠ 0
  halfSumPosCoroots_regular :
    Module.finrank ℂ (lieCentralizer ℂ 𝔤 halfSumPosCoroots) = LieAlgebra.rank ℂ 𝔤
  no_joint_centralizer :
    ∀ v : 𝔤, ⁅halfSumPosCoroots, v⁆ = 0 →
      ⁅∑ i, simpleRootVector i, v⁆ = 0 → v = 0
  halfSumPosCoroots_odd_dim_irreducibles :
    ∀ {h e f : 𝔤} (_hprinc_h : h = (2 : ℂ) • halfSumPosCoroots)
      (_hprinc_e : e = ∑ i, simpleRootVector i)
      {V : Submodule ℂ 𝔤} (_hirr : IsSl2IrreducibleSubmoduleOf h e f V),
      ¬ Even (Module.finrank ℂ V)
end

end LieAlgebra
