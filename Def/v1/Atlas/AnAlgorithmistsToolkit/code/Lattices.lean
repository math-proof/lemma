/- https://github.com/facebookresearch/atlas-lean/blob/main/v1/Atlas/AnAlgorithmistsToolkit/code/Lattices.lean -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Group.GeometryOfNumbers
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Submodule Module ZSpan Set Metric

namespace Lattice2D

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def IsReducedBasis (u v : E) : Prop :=
  ‖u‖ ≤ ‖v‖ ∧ 2 * |@inner ℝ E _ u v| ≤ ‖u‖ ^ 2

def IsLatticeVector (u v : E) (w : E) : Prop :=
  ∃ a b : ℤ, w = (a : ℝ) • u + (b : ℝ) • v

end Lattice2D

open InnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gramSchmidtCoeff (f : Fin n → E) (i k : Fin n) : ℝ :=
  @inner ℝ E _ (gramSchmidt ℝ f k) (f i) / (‖gramSchmidt ℝ f k‖ ^ 2)

end
