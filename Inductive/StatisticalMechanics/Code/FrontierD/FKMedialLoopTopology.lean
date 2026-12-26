/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierD/FKMedialLoopTopology.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Theorem.StatisticalMechanics.Code.FrontierD.FKLoopSixVertexLocalCorrespondence.Part5
open SimpleGraph


namespace StatMech.FrontierD

set_option backward.isDefEq.respectTransparency false in
public inductive FKMedialSide
  | west | east | south | north
deriving DecidableEq, Fintype

end StatMech.FrontierD
