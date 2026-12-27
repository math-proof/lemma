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
public import Def.v1.Atlas.LieGroups.code.NilpotentCone.Part5
public import Structure.LieAlgebra.SubMulFiltrationDomain.Function_WithBotInt.Eq.Ne.All_ImpNeS.All_ImpNe_0Imp_LeAdd.All_ImpNe_0Imp_NotLtAdd
public import Structure.LieAlgebra.SubMulFiltration.Function_WithBotInt.Eq.Ne.All_ImpNeS.All_ImpNe_0Imp_LeAdd

@[expose] public section

noncomputable section

open scoped LieAlgebra

open Set

namespace LieAlgebra

variable (R : Type*) [CommRing R]

variable (L : Type*) [LieRing L] [LieAlgebra R L]

variable {R L}

variable [Module.Finite R L] [Module.Free R L]

section PrincipalSl2

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
  [LieAlgebra.IsSemisimple ℂ 𝔤]
  [Module.Finite ℂ 𝔤] [Module.Free ℂ 𝔤]

def SubMulFiltration.toSubMulFiltrationDomain {R : Type*} [Ring R]
    (F : SubMulFiltration R)
    (hgr : ∀ a b : R, a ≠ 0 → b ≠ 0 → ¬(F.v a + F.v b < F.v (a * b))) :
    SubMulFiltrationDomain R :=
  { v := F.v
    v_zero := F.v_zero
    v_one := F.v_one
    v_nonzero := F.v_nonzero
    v_submul := F.v_submul
    gr_domain := hgr }

end PrincipalSl2
end LieAlgebra
end
