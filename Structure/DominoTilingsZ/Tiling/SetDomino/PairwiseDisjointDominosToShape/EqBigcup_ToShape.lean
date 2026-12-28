/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.
-/

module
public import Mathlib
public import Theorem.Combinatorics.Enumerative.WeightedSets.Part2
@[expose] public section
open PowerSeries Finset BigOperators


namespace DominoTilingsZ

variable {R : Type*} [CommSemiring R]
/-- A domino tiling of a shape S is a set partition of S into dominos
    (Definition \ref{def.domino.shapes-and-tilings}(d)) -/
structure Tiling (S : Shape) where
  /-- The set of dominos in the tiling -/
  dominos : Set Domino
  /-- The dominos are pairwise disjoint -/
  pairwise_disjoint : Set.PairwiseDisjoint dominos Domino.toShape
  /-- The union of dominos equals the shape -/
  cover : ⋃ d ∈ dominos, d.toShape = S

end DominoTilingsZ
