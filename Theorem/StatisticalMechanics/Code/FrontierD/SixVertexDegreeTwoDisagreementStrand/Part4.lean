module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part3
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part4
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part5
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexDisagreementComponentCType.Part3
public import Theorem.StatisticalMechanics.Code.FrontierD.FKMedialLoopTopology.Part4
public import Def.StatisticalMechanics.Code.FrontierD.FKRectTorusMedial.Part5
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part5
open Finset
public section


/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexDegreeTwoDisagreementStrand.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

noncomputable section

theorem sixVertexDisagreementBondMate_involutive
  {T : EvenTorus} {ω η : SixVertexArrows T}
  (d : SixVertexDisagreementDart ω η) :
  sixVertexDisagreementBondMate
    (sixVertexDisagreementBondMate d) = d := by
  apply Subtype.ext
  exact sixVertexTorusDartBondMate_involutive T d.1

theorem sixVertexDisagreementDart_side_mem
  {T : EvenTorus} {ω η : SixVertexArrows T}
  (d : SixVertexDisagreementDart ω η) :
  d.1.2 ∈ sixVertexLocalDisagreementSides
    (sixVertexLocalIncomingPattern ω d.1.1)
    (sixVertexLocalIncomingPattern η d.1.1) := by
  have hd := d.2
  rwa [mem_sixVertexLocalDisagreementSides,
    sixVertexLocalIncomingPattern_ne_iff_edgeDisagrees]

theorem sixVertexDisagreementDart_local_card_eq_two
  {T : EvenTorus} {ω η : SixVertexArrows T}
  (h : SixVertexLocallyDegreeTwo ω η)
  (d : SixVertexDisagreementDart ω η) :
  (sixVertexLocalDisagreementSides
    (sixVertexLocalIncomingPattern ω d.1.1)
    (sixVertexLocalIncomingPattern η d.1.1)).card = 2 := by
  obtain hzero | htwo := h d.1.1
  ·
    have hmem := sixVertexDisagreementDart_side_mem d
    rw [Finset.card_eq_zero.mp hzero] at hmem
    simp at hmem
  · exact htwo


end
end StatMech.FrontierD
