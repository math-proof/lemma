module
public import Mathlib
public import Theorem.StatisticalMechanics.Code.Percolation.TreePercolation.Part4
open Set Finset
open scoped NNReal


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Percolation/TreePercolation.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech

namespace Percolation

@[expose]
noncomputable def survivalProb (b : ℕ) (p : ℝ) : ℝ := 1 - extinctionProb b p

end Percolation
end StatMech
