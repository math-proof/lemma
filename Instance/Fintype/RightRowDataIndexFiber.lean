module
public import Theorem.StatisticalMechanics.Code.FrontierA.GrahamComponentExchangeSupportTag.Part2
public import Def.StatisticalMechanics.Code.FrontierA.GrahamComponentExchangeUnitPacking.Part2
open Finset


public section
noncomputable section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/GrahamComponentExchangeUnitPacking.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.GrahamGHS.FourColor

variable {I W : Type*} [Fintype I] [DecidableEq I]
  [Fintype W] [DecidableEq W]



noncomputable instance instFintypeRightRowDataIndexFiber
    (ends : I → Sym2 W) (m : Finset I) (j k l zero : W)
    (R : rightRowSupportIndex ends m j k l zero) :
    Fintype (rightRowDataIndexFiber ends m j k l zero R) := by
  classical
  exact Fintype.subtype (Finset.univ.filter fun d => d.1 = R) (by simp)

end StatMech.GrahamGHS.FourColor
