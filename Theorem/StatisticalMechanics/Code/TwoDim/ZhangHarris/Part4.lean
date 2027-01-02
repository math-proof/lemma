module
import all Def.StatisticalMechanics.Code.TwoDim.ZhangHarris.Part4
import all Def.StatisticalMechanics.Code.TwoDim.ZhangFixedK.Part5
import all Def.StatisticalMechanics.Code.Lattice.Clusters.Part6
public import Theorem.StatisticalMechanics.Code.Probability.InfiniteHarris.Part3
public import Theorem.StatisticalMechanics.Code.TwoDim.ZhangFixedK.Part12
public import Theorem.StatisticalMechanics.Code.Percolation.DctItem2.Part2
public import Def.StatisticalMechanics.Code.TwoDim.ZhangHarris.Part4
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/TwoDim/ZhangHarris.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.TwoDim

open StatMech.Lattice StatMech.Percolation StatMech.Universality

open StatMech.RSW.Box

theorem zih_rightArmFrom_dependsOn (y : Site 2) (N : ℕ) :
    StatMech.DependsOn {omega | zfk_RightArmFrom omega y N}
      (zih_rightSquareEdges N) := by
  intro omega omega' hagree
  have hcoord : ∀ a b : Site 2, a ∈ zfk_rightSquare N → b ∈ zfk_rightSquare N →
      omega s(a, b) = omega' s(a, b) := by
    intro a b ha hb
    symm
    apply hagree
    rw [Finset.mem_coe, zih_rightSquareEdges, mem_edgesWithinFinset]
    refine ⟨a, ?_, b, ?_, rfl⟩ <;>
      simpa [zih_rightSquareFinset, zfk_rightSquare] using ‹_›
  have hG : openSubgraphInduce 2 omega (zfk_rightSquare N) =
      openSubgraphInduce 2 omega' (zfk_rightSquare N) := by
    apply SimpleGraph.ext
    ext a b
    simp only [openSubgraphInduce_adj, openSubgraph_adj]
    rw [hcoord a b a.2 b.2]
  unfold zfk_RightArmFrom ConnectedWithin
  simp only [Set.mem_setOf_eq, hG]

end StatMech.TwoDim
