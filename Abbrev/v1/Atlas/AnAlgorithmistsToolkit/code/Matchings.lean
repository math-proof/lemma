/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/Matchings.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.Convex.Birkhoff
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.Matchings.Part3
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.Matchings.Part2
public import Structure.Matchings.PartialMatching.SizedMatching.FinsetProdFinS.All_Adj_1_2.All_ImpIn_EdgesImp_ImpEqS.All_ImpIn_EdgesImp_ImpEqS.EqCardEdges
public import Instance.DecidableEq.SizedMatching
public import Instance.Fintype.SizedMatching
public import Instance.Fintype.ChainVertex
public import Instance.DecidableEq.ChainVertex
@[expose] public section

open Finset


namespace Matchings

attribute [instance] BipartiteGraph.decAdj

namespace PartialMatching

variable {n : ℕ} {G : BipartiteGraph n} (M : PartialMatching G)

abbrev PerfMatching {n : ℕ} (G : BipartiteGraph n) : Type := SizedMatching G n

end PartialMatching
end Matchings
