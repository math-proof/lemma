/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/GeometryOfManifolds/code/PontrjaginObstructions.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Tactic
public import Def.v1.Atlas.GeometryOfManifolds.code.PontrjaginObstructions.Part4
public import Structure.HasFirstChernClassGeneral.FunctionFinRankH2ObsDataInt
@[expose] public section
open scoped Manifold


/-- Theorem 2 (almost-complex existence): there exists an almost complex structure $J$ on $M^4$
with $\alpha = c_1(TM, J)$ iff $\alpha^2 \cdot [M] = 2\chi + 3\sigma$ and
$\alpha \cdot [A] \equiv Q([A], [A]) \pmod 2$ for every $[A] \in H_2(M; \mathbb{Z})$. -/
structure AlmostComplexObstructionData (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ⊤ M] [CompactSpace M]
    [htop : Mfd4Topology M] where
  rank_H2 : ℕ
  rank_eq : rank_H2 = htop.Q.b₂
  pairing : (Fin rank_H2 → ℤ) → (Fin rank_H2 → ℤ) → ℤ
  pairing_symm : ∀ (α β : Fin rank_H2 → ℤ), pairing α β = pairing β α
