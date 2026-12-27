/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Exact3D/ComponentThirdSplit.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic.DeriveFintype
set_option backward.isDefEq.respectTransparency false


namespace StatMech

namespace Exact3D

public inductive UnpaidRemainderReservoirSplitBranch : Type
  | nonpositive
  | mainGap
  | emptyGap
  | mixedGap
  deriving DecidableEq, Fintype


end Exact3D
end StatMech
