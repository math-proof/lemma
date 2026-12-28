module
import all Def.StatisticalMechanics.Code.Walls.bc20mengerroute
public import Theorem.StatisticalMechanics.Code.Walls.bc19menger.Part5
public import Theorem.StatisticalMechanics.Code.Percolation.MengerRouting.Part3
public import Theorem.StatisticalMechanics.Code.Percolation.AvoidingAttachment.Part3
public import Theorem.StatisticalMechanics.Code.Walls.bc20mengerroute
open StatMech.Lattice StatMech.ConfigSpace SimpleGraph
open StatMech.Percolation StatMech.Percolation.DisjointPaths


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/Walls/bc20mengerroute.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.Walls

variable {d : ℕ}


noncomputable def bc20_mapWalk (d m : ℕ) (ω : ConfigSpace (Sym2 (Site d)))
    {u v : box d m} (p : (bc20_boxGraph d m ω).Walk u v) :
    (openSubgraph d ω).Walk (u : Site d) (v : Site d) :=
  p.map (Embedding.induce (box d m)).toHom

end StatMech.Walls
