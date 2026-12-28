/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/Buildings/code/BNPair/CellMulFiniteProof.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coxeter.Basic
public import Mathlib.GroupTheory.Coxeter.Length
public import Def.v1.Atlas.Buildings.code.BNPair.Basic
public import Structure.BNPairAxioms.All_Imp_SubsetSetMulBruhatCellSBp_BruhatCell_Mul_SimpleToCoxeterSystem.All_Imp_SubsetSetMulBruhatCellSBp_UnionBruhatCellS.All_ImpEqU3A0Bp_SimpleToCoxeterSystem
public import Mathlib.Tactic.Group
public import Theorem.v1.Atlas.Buildings.code.BNPair.CellMulFiniteProof

@[expose] public section

set_option linter.unusedSectionVars false

open scoped Classical

variable {G : Type*} [Group G] {B_idx : Type*} {M : CoxeterMatrix B_idx}


namespace CellMulFinite

open BNPair

/-- The (at most two-element) finset $\{ws, w\}$ covering $C(w) \cdot C(s)$ in the union of cells. -/
noncomputable def setMul_bruhatCell_simple_finset (_bp : BNPair G M) (_ax : BNPairAxioms _bp)
    (w : M.Group) (s : B_idx) : Finset M.Group :=
  {w * M.toCoxeterSystem.simple s, w}

end CellMulFinite
