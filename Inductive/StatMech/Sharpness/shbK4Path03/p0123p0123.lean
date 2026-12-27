/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Sharpness/BackboneSupportLexCounterexample.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import Mathlib.Tactic.DeriveFintype
set_option backward.isDefEq.respectTransparency false


namespace StatMech.Sharpness

public inductive shbK4Path03
  | p0123 | p013 | p0213 | p023 | p03
  deriving DecidableEq, Fintype


end StatMech.Sharpness
