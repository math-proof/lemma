module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Universality.HexLattice.Part11
public import Structure.StatisticalMechanics.Code.Universality.HexBridgeDecomp


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Universality/HexBridgeDecomp.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Universality

open List


namespace HexBridge

@[expose]
def rungs (b : HexBridge) : List (ℕ × ℤ) := b.content.map (fun t => (b.width, t))


end HexBridge
end StatMech.Universality
