/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section37.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sets.Opens
public section

open TopologicalSpace

namespace PoincareDuality

universe u

section OpenNhdsColimit

variable {α : Type u} [TopologicalSpace α]

/-- An open neighbourhood of a set $K$: an open subset $U \subseteq \alpha$ together with
the inclusion $K \subseteq U$. The indexing category for the Čech-cohomology colimit. -/
structure OpenNhdsOfSet (K : Set α) where
  toOpens : Opens α
  subset_carrier : K ⊆ toOpens.carrier

end OpenNhdsColimit
end PoincareDuality
