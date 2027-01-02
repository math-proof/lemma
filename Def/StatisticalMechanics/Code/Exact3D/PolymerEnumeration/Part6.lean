module
public import Theorem.StatisticalMechanics.Code.Exact3D.LatticeRG.Part17
public import Def.StatisticalMechanics.Code.Exact3D.Intervals.Part12
public import Structure.StatisticalMechanics.Code.Exact3D.PolymerEnumeration
public import Abbrev.BoundedPolymerCase.Type.Nat.Nat


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Exact3D/PolymerEnumeration.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Exact3D

open StatMech.Lattice

noncomputable section

namespace BoundedPolymerCase

def supportKey {d R : ℕ} (s : Finset (BoundedSite d R)) : List (List ℤ) :=
  (s.map (BoundedSite.coordinateEmbedding d R)).sort

end BoundedPolymerCase
end
end Exact3D
end StatMech
