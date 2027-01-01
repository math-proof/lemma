module
public import Theorem.StatisticalMechanics.Code.Sharpness.BackboneSupportLexParityBridge.Part7
public import Theorem.StatisticalMechanics.Code.Sharpness.BackboneSelectorCompatible.Part5
import all Def.StatisticalMechanics.Code.Sharpness.BackboneSupportLexK4Realization
public meta import Inductive.StatisticalMechanics.Code.Sharpness.BackboneSupportLexCounterexample
public import Def.StatisticalMechanics.Code.Sharpness.BackboneSupportLexK4Realization
open Finset SimpleGraph
open scoped BigOperators
set_option maxHeartbeats 1600000


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Sharpness/BackboneSupportLexK4Realization.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Sharpness

theorem shbK4Edge.code_injective : Function.Injective shbK4Edge.code := by
  native_decide


end StatMech.Sharpness
