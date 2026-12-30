/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexAllWidthStripGeometry.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Theorem.StatisticalMechanics.Code.Universality.HexFiniteStripEnum.Part6
public import Theorem.StatisticalMechanics.Code.Universality.HexStripCountsClose.Part3


namespace StatMech.Universality

open Complex HexWalk

noncomputable section
set_option backward.isDefEq.respectTransparency false

public inductive HexAWColor
  | black
  | white
  deriving DecidableEq, Repr, Fintype


end
end StatMech.Universality
