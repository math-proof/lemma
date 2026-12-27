/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/ProbabilisticMethodsInCombinatorics/code/AlgorithmicLLL.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib
public import Def.v1.Atlas.ProbabilisticMethodsInCombinatorics.code.AlgorithmicLLL
public import Structure.AlgorithmicLLL.KCNF.Nat.Nat.Nat.Nat.Le3.Lt0NumVars
@[expose] public section


namespace AlgorithmicLLL

variable {Clause : Type*} {State : Type*}
variable {sys : FixSystem Clause State}
/-- A `MoserKCNF` is a `KCNF` satisfying Moser's sharing condition $\text{maxShared} \le 2^{k-3}$,
the hypothesis under which Moser's algorithm provably finds a satisfying assignment. -/
structure MoserKCNF extends KCNF where
  hshared : maxShared ≤ 2 ^ (k - 3)

end AlgorithmicLLL
