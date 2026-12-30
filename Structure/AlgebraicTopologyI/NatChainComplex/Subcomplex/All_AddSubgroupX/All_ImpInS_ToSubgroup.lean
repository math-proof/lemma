/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section8.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.AlgebraicTopologyI.NatChainComplex.FunctionNat.All_AddCommGroup.All_Function.All_EqComp
@[expose] public section


namespace AlgebraicTopologyI

open AlgebraicTopologyI
attribute [local instance] NatChainComplex.instAddCommGroup
/-- The singular chain complex `S_*(X)` of a topological space `X`, packaged as a
`NatChainComplex`: in degree `n` the group is `SingularChains n X`, with differential
the singular boundary map. -/
structure NatChainComplex.Subcomplex (B : NatChainComplex) where
  toSubgroup : ∀ n, AddSubgroup (B.X n)
  d_maps : ∀ n (x : B.X (n + 1)), x ∈ toSubgroup (n + 1) → B.d n x ∈ toSubgroup n

end AlgebraicTopologyI
