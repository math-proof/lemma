module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part4
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part9
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexDisagreementDecomposition
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexLocalDisagreementSwitch.Part4
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexDisagreementComponentCType.Part3
public import Theorem.StatisticalMechanics.Code.FrontierD.FKMedialLoopTopology.Part4
public import Def.StatisticalMechanics.Code.FrontierD.FKRectTorusMedial.Part5
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexDegreeTwoDisagreementStrand.Part9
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

@[simp] theorem sixVertexTorusDartEdge_outgoingDart
    {T : EvenTorus} (omega : SixVertexArrows T)
    (e : SixVertexTorusEdge T) :
    sixVertexTorusDartEdge T (sixVertexTorusEdgeOutgoingDart omega e) = e := by
  rcases e with ⟨dir, ⟨i, j⟩⟩
  fin_cases dir <;> cases h : omega.horizontal (i, j) <;>
    cases hv : omega.vertical (i, j) <;>
    simp [sixVertexTorusEdgeOutgoingDart, sixVertexTorusDartEdge,
      sixVertexTorusIncidentEdge, h, hv,
      svCyclicPred_finitePeriodicSucc]

@[simp] theorem sixVertexTorusEdgeOutgoingDart_incoming
    {T : EvenTorus} (omega : SixVertexArrows T)
    (e : SixVertexTorusEdge T) :
    sixVertexLocalIncomingPattern omega
        (sixVertexTorusEdgeOutgoingDart omega e).1
        (sixVertexTorusEdgeOutgoingDart omega e).2 = false := by
  rcases e with ⟨dir, ⟨i, j⟩⟩
  fin_cases dir <;> cases h : omega.horizontal (i, j) <;>
    cases hv : omega.vertical (i, j) <;>
    simp [sixVertexTorusEdgeOutgoingDart, sixVertexLocalIncomingPattern,
      fkLoopWestIncoming, fkLoopEastIncoming, fkLoopSouthIncoming,
      fkLoopNorthIncoming, h, hv, svCyclicPred_finitePeriodicSucc]


theorem sixVertexTorusEdgeOutgoingDart_edge_of_incoming_false
    {T : EvenTorus} (omega : SixVertexArrows T)
    (d : SixVertexTorusDart T)
    (hout : sixVertexLocalIncomingPattern omega d.1 d.2 = false) :
    sixVertexTorusEdgeOutgoingDart omega
      (sixVertexTorusDartEdge T d) = d := by
  rcases d with ⟨⟨i, j⟩, side⟩
  fin_cases side <;>
    simp [sixVertexTorusEdgeOutgoingDart, sixVertexTorusDartEdge,
      sixVertexTorusIncidentEdge, sixVertexLocalIncomingPattern,
      fkLoopWestIncoming, fkLoopEastIncoming, fkLoopSouthIncoming,
      fkLoopNorthIncoming, finitePeriodicSucc_cyclicPred,
      svCyclicPred_finitePeriodicSucc] at hout ⊢ <;>
    first | exact hout | simp [hout]


end
end StatMech.FrontierD
