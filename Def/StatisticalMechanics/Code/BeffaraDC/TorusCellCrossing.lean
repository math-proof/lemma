/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/BeffaraDC/TorusCellCrossing.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Theorem.StatisticalMechanics.Code.Onsager.Torus
public import Abbrev.StatisticalMechanics.Code.BeffaraDC.TorusCellCrossing

@[expose] public section

open SimpleGraph


namespace StatMech.BeffaraDC

open StatMech.Onsager


def torusHorizontalEdge (L : ℕ) [Fact (2 < L)] (x y : ZMod L) :
    TorusAmbientEdge L :=
  ⟨(s((x, y), (x + 1, y)) : Sym2 (ZMod L × ZMod L)), by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    change onsTorusAdj L (x, y) (x + 1, y)
    exact Or.inr ⟨rfl, Or.inr (by ring)⟩⟩


def torusVerticalEdge (L : ℕ) [Fact (2 < L)] (x y : ZMod L) :
    TorusAmbientEdge L :=
  ⟨(s((x, y), (x, y + 1)) : Sym2 (ZMod L × ZMod L)), by
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    change onsTorusAdj L (x, y) (x, y + 1)
    exact Or.inl ⟨rfl, Or.inr (by ring)⟩⟩

end StatMech.BeffaraDC
