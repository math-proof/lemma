/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/HallTheorem.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hall
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.Expanders.Part2
public import Abbrev.ExpanderDiameter.Nat.SimpleGraph
public import Theorem.Nat.Atlas.v1.AnAlgorithmistsToolkit.code.Expanders
public import Structure.v1.Atlas.AnAlgorithmistsToolkit.code.HallTheorem

@[expose] public section

open Finset Function SimpleGraph


namespace HallTheorem

def RoutingAssignment (N numLayers : ℕ) (α : ℝ) :=
  Fin numLayers → LayerAssignment N α

def uniqueNeighbors {L R : Type*} [DecidableEq L] [DecidableEq R]
    (neighbors : L → Finset R) (S : Finset L) : Finset R :=
  (S.biUnion neighbors).filter fun r => (S.filter fun l => r ∈ neighbors l).card = 1

end HallTheorem

namespace SimpleGraph

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]

def rightDegreeInS (S : Finset L) (r : R) : ℕ :=
  (S.filter fun l => G.Adj (Sum.inl l) (Sum.inr r)).card

def uniqueNeighbors (S : Finset L) : Finset R :=
  Finset.univ.filter fun r => G.rightDegreeInS S r = 1

def multiNeighbors (S : Finset L) : Finset R :=
  Finset.univ.filter fun r => G.rightDegreeInS S r ≥ 2

def IsBipartiteOn : Prop :=
  (∀ l₁ l₂ : L, ¬G.Adj (Sum.inl l₁) (Sum.inl l₂)) ∧
  (∀ r₁ r₂ : R, ¬G.Adj (Sum.inr r₁) (Sum.inr r₂))

end SimpleGraph
