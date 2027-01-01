module
import all Def.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairExplicitDecoration.Part4
public import Theorem.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairCTypeHall.Part4
public import Def.StatisticalMechanics.Code.FrontierD.SixVertexMarkedPairExplicitDecoration.Part4
open Finset


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/SixVertexMarkedPairExplicitDecoration.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierD

noncomputable section

theorem mem_sixVertexExplicitMarkedSiteProjection_iff
    {T : EvenTorus} {omega eta : SixVertexArrows T} {k : Nat}
    (decoration : SixVertexExplicitMarkedPairDecoration omega eta k)
    (layer : Bool) (v : T.Vertex) :
    (layer, v) ∈ sixVertexExplicitMarkedSiteProjection decoration ↔
      ∃ site ∈ decoration.1.1, site.1 = (layer, v) := by
  simp [sixVertexExplicitMarkedSiteProjection]


end
end StatMech.FrontierD
