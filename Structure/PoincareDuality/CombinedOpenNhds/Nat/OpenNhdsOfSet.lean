/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AlgebraicTopologyI/code/Section37.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Structure.v1.Atlas.AlgebraicTopologyI.code.Section37
@[expose] public section


namespace PoincareDuality

universe u
variable {α : Type u} [TopologicalSpace α]
/-- An "indexed" open neighbourhood: a pair $(k, U)$ where $U$ is an open neighbourhood of
$A_k$. Used to interpolate between the colimits along the family $\{A_k\}$ and the colimit
along their intersection, in the proof of Lemma 37.2. -/
structure CombinedOpenNhds (A : ℕ → Set α) where
  idx : ℕ
  nhd : OpenNhdsOfSet (A idx)

end PoincareDuality
