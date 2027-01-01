module
public import Theorem.StatisticalMechanics.Code.FrontierA.LeeYangDisjointUnion
public import Def.StatisticalMechanics.Code.FrontierA.LeeYangSingleEdge.Part4
public import Instance.StatisticalMechanics.Code.FrontierA.LeeYangSingleEdge
open scoped BigOperators
open Finset Polynomial


public section

/- https://github.com/facebookresearch/atlas-lean/blob/main/Atlas/StatisticalMechanics/Code/FrontierA/LeeYangSingleEdge.lean -/
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
namespace StatMech.FrontierA

open StatMech.Ising StatMech.FrontierB


noncomputable instance finiteMatchingDecidableAdj : (n : ℕ) →
    DecidableRel (finiteMatching n).Adj
  | 0 => by
      classical
      simp only [finiteMatching]
      infer_instance
  | n + 1 => by
      classical
      simp only [finiteMatching]
      exact Classical.decRel _


end StatMech.FrontierA
