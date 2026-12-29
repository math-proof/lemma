/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/RandomWalks.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Real.Basic
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.Cheeger
public import Theorem.Nat.Atlas.v1.AnAlgorithmistsToolkit.code.Cheeger
public import Theorem.Nat.Atlas.v1.AnAlgorithmistsToolkit.code.Expanders
public import Theorem.Nat.Atlas.v1.AnAlgorithmistsToolkit.code.HallTheorem
public import Lemma.Nat.Atlas.v1.AnAlgorithmistsToolkit.code.LovaszSimonovits
public import Theorem.Nat.Atlas.v1.AnAlgorithmistsToolkit.code.CanonicalPaths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.Expanders.Part2
public import Abbrev.ExpanderDiameter.Nat.SimpleGraph
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.HallTheorem.Part2
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.LovaszSimonovits
public import Def.v1.Atlas.AnAlgorithmistsToolkit.code.CanonicalPaths
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace RandomWalks

open Matrix SimpleGraph Module.End Finset

section StationaryDist

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def stationaryDist (v : V) : ℝ :=
  (G.degree v : ℝ) / (∑ u : V, (G.degree u : ℝ))

noncomputable def walkMatrix : Matrix V V ℝ :=
  fun i j => (G.adjMatrix ℝ i j) / (G.degree j : ℝ)

noncomputable def stationaryVec : V → ℝ :=
  fun v => (G.degree v : ℝ) / (∑ u : V, (G.degree u : ℝ))

end StationaryDist

section LazyWalk

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def rwMatrixGen : Matrix V V ℝ :=
  G.adjMatrix ℝ * Matrix.diagonal (fun v => (G.degree v : ℝ)⁻¹)

noncomputable def normWalkMatrix : Matrix V V ℝ :=
  Matrix.diagonal (fun v => (Real.sqrt (G.degree v : ℝ))⁻¹) *
    G.adjMatrix ℝ *
    Matrix.diagonal (fun v => (Real.sqrt (G.degree v : ℝ))⁻¹)

noncomputable def lazyRwMatrixGen : Matrix V V ℝ :=
  (2 : ℝ)⁻¹ • (1 + G.adjMatrix ℝ * Matrix.diagonal (fun v => (G.degree v : ℝ)⁻¹))

noncomputable def normLazyWalkMatrix : Matrix V V ℝ :=
  (2 : ℝ)⁻¹ • (1 +
    Matrix.diagonal (fun v => (Real.sqrt (G.degree v : ℝ))⁻¹) *
    G.adjMatrix ℝ *
    Matrix.diagonal (fun v => (Real.sqrt (G.degree v : ℝ))⁻¹))

variable (d : ℕ)

noncomputable def lazyRwMatrix : Matrix V V ℝ :=
  (2 : ℝ)⁻¹ • (1 + (d : ℝ)⁻¹ • G.adjMatrix ℝ)

end LazyWalk

section LazySymmetry

variable {V : Type*} [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable def l2Norm {V : Type*} [Fintype V] (f : V → ℝ) : ℝ :=
  Real.sqrt (∑ v : V, (f v) ^ 2)

noncomputable def l2Dist {V : Type*} [Fintype V] (p q : V → ℝ) : ℝ :=
  l2Norm (p - q)

end LazySymmetry
end RandomWalks
